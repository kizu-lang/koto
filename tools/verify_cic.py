from fractions import Fraction
import json
import os
import sys

_TOOLS_DIR = os.path.dirname(os.path.abspath(__file__))
if _TOOLS_DIR not in sys.path:
    sys.path.insert(0, _TOOLS_DIR)

import verify_num

sys.setrecursionlimit(20000)

MAX_UNIV_LEVEL = 1000000

UNARY_REAL_MAP = {
    "Rabs": "abs",
    "Rsqrt": "sqrt",
    "Rexp": "exp",
    "Rsin": "sin",
    "Rcos": "cos",
    "Rln": "ln",
    "Ratan": "atan",
    "Rf32_round": "round_f32",
    "Rf32_sqrt": "f32_sqrt",
    "Rf64_round": "round_f64",
    "Rf64_sqrt": "f64_sqrt",
}

BINARY_REAL_MAP = {
    "Radd": "add",
    "Rsub": "sub",
    "Rmul": "mul",
    "Rdiv": "div",
    "Rf32_add": "f32_add",
    "Rf32_sub": "f32_sub",
    "Rf32_mul": "f32_mul",
    "Rf32_div": "f32_div",
    "Rf64_add": "f64_add",
    "Rf64_sub": "f64_sub",
    "Rf64_mul": "f64_mul",
    "Rf64_div": "f64_div",
}

NULLARY_REAL_MAP = {
    "Rpi": "pi",
    "Re": "e",
}


class CicError(Exception):
    pass


def mk_sort(u):
    return ("Sort", u)


def mk_bvar(i):
    return ("BVar", i)


def mk_fvar(fid, name="_"):
    return ("FVar", fid, name)


def mk_const(name, u=0):
    return ("Const", name, u)


def mk_app(f, a):
    return ("App", f, a)


def mk_lam(x, ty, body):
    return ("Lam", x, ty, body)


def mk_pi(x, dom, cod):
    return ("Pi", x, dom, cod)


def mk_let(x, ty, val, body):
    return ("Let", x, ty, val, body)


def parse_term(obj, depth=0):
    if depth > 512:
        raise CicError("term JSON exceeds max nesting depth")
    if not isinstance(obj, dict):
        raise CicError("term JSON must be an object")
    k = obj.get("k")
    if k == "Sort":
        u = obj.get("u")
        if type(u) is not int or u < 0 or u > MAX_UNIV_LEVEL:
            raise CicError(f"invalid Sort level: {u!r}")
        return mk_sort(u)
    if k == "BVar":
        i = obj.get("i")
        if type(i) is not int or i < 0:
            raise CicError(f"invalid BVar index: {i!r}")
        return mk_bvar(i)
    if k == "Const":
        n = obj.get("n")
        u = obj.get("u", 0)
        if not isinstance(n, str) or not n:
            raise CicError(f"invalid Const name: {n!r}")
        if type(u) is not int or u < 0 or u > MAX_UNIV_LEVEL:
            raise CicError(f"invalid Const level: {u!r}")
        return mk_const(n, u)
    if k == "App":
        return mk_app(parse_term(obj.get("f"), depth + 1), parse_term(obj.get("a"), depth + 1))
    if k == "Lam":
        x = obj.get("x")
        if not isinstance(x, str):
            raise CicError("invalid Lam binder name")
        return mk_lam(x, parse_term(obj.get("t"), depth + 1), parse_term(obj.get("b"), depth + 1))
    if k == "Pi":
        x = obj.get("x")
        if not isinstance(x, str):
            raise CicError("invalid Pi binder name")
        return mk_pi(x, parse_term(obj.get("a"), depth + 1), parse_term(obj.get("b"), depth + 1))
    if k == "Let":
        x = obj.get("x")
        if not isinstance(x, str):
            raise CicError("invalid Let binder name")
        return mk_let(
            x,
            parse_term(obj.get("t"), depth + 1),
            parse_term(obj.get("v"), depth + 1),
            parse_term(obj.get("b"), depth + 1),
        )
    raise CicError(f"unknown or forbidden term kind: {k!r}")


def is_closed(term, depth=0):
    k = term[0]
    if k == "BVar":
        return 0 <= term[1] < depth
    if k == "FVar":
        return False
    if k == "Sort":
        return 0 <= term[1] <= MAX_UNIV_LEVEL
    if k == "Const":
        return 0 <= term[2] <= MAX_UNIV_LEVEL
    if k == "App":
        return is_closed(term[1], depth) and is_closed(term[2], depth)
    if k == "Lam" or k == "Pi":
        return is_closed(term[2], depth) and is_closed(term[3], depth + 1)
    if k == "Let":
        return is_closed(term[2], depth) and is_closed(term[3], depth) and is_closed(term[4], depth + 1)
    return False


def lift(term, cutoff, delta):
    if delta == 0:
        return term
    k = term[0]
    if k == "BVar":
        return mk_bvar(term[1] + delta) if term[1] >= cutoff else term
    if k == "Sort" or k == "FVar" or k == "Const":
        return term
    if k == "App":
        return mk_app(lift(term[1], cutoff, delta), lift(term[2], cutoff, delta))
    if k == "Lam":
        return mk_lam(term[1], lift(term[2], cutoff, delta), lift(term[3], cutoff + 1, delta))
    if k == "Pi":
        return mk_pi(term[1], lift(term[2], cutoff, delta), lift(term[3], cutoff + 1, delta))
    if k == "Let":
        return mk_let(
            term[1],
            lift(term[2], cutoff, delta),
            lift(term[3], cutoff, delta),
            lift(term[4], cutoff + 1, delta),
        )
    raise CicError(f"unexpected term kind in lift: {k}")


def subst_bvar(term, depth, rep):
    k = term[0]
    if k == "BVar":
        if term[1] == depth:
            return lift(rep, 0, depth)
        if term[1] > depth:
            return mk_bvar(term[1] - 1)
        return term
    if k == "Sort" or k == "FVar" or k == "Const":
        return term
    if k == "App":
        return mk_app(subst_bvar(term[1], depth, rep), subst_bvar(term[2], depth, rep))
    if k == "Lam":
        return mk_lam(term[1], subst_bvar(term[2], depth, rep), subst_bvar(term[3], depth + 1, rep))
    if k == "Pi":
        return mk_pi(term[1], subst_bvar(term[2], depth, rep), subst_bvar(term[3], depth + 1, rep))
    if k == "Let":
        return mk_let(
            term[1],
            subst_bvar(term[2], depth, rep),
            subst_bvar(term[3], depth, rep),
            subst_bvar(term[4], depth + 1, rep),
        )
    raise CicError(f"unexpected term kind in subst_bvar: {k}")


def subst_fvar(term, fid, rep, depth=0):
    k = term[0]
    if k == "FVar":
        return lift(rep, 0, depth) if term[1] == fid else term
    if k == "Sort" or k == "BVar" or k == "Const":
        return term
    if k == "App":
        return mk_app(subst_fvar(term[1], fid, rep, depth), subst_fvar(term[2], fid, rep, depth))
    if k == "Lam":
        return mk_lam(term[1], subst_fvar(term[2], fid, rep, depth), subst_fvar(term[3], fid, rep, depth + 1))
    if k == "Pi":
        return mk_pi(term[1], subst_fvar(term[2], fid, rep, depth), subst_fvar(term[3], fid, rep, depth + 1))
    if k == "Let":
        return mk_let(
            term[1],
            subst_fvar(term[2], fid, rep, depth),
            subst_fvar(term[3], fid, rep, depth),
            subst_fvar(term[4], fid, rep, depth + 1),
        )
    raise CicError(f"unexpected term kind in subst_fvar: {k}")


def abstract_fvar(term, fid, depth=0):
    k = term[0]
    if k == "FVar":
        return mk_bvar(depth) if term[1] == fid else term
    if k == "BVar":
        return mk_bvar(term[1] + 1) if term[1] >= depth else term
    if k == "Sort" or k == "Const":
        return term
    if k == "App":
        return mk_app(abstract_fvar(term[1], fid, depth), abstract_fvar(term[2], fid, depth))
    if k == "Lam":
        return mk_lam(term[1], abstract_fvar(term[2], fid, depth), abstract_fvar(term[3], fid, depth + 1))
    if k == "Pi":
        return mk_pi(term[1], abstract_fvar(term[2], fid, depth), abstract_fvar(term[3], fid, depth + 1))
    if k == "Let":
        return mk_let(
            term[1],
            abstract_fvar(term[2], fid, depth),
            abstract_fvar(term[3], fid, depth),
            abstract_fvar(term[4], fid, depth + 1),
        )
    raise CicError(f"unexpected term kind in abstract_fvar: {k}")


def occurs_const(term, name):
    k = term[0]
    if k == "Const":
        return term[1] == name
    if k == "Sort" or k == "BVar" or k == "FVar":
        return False
    if k == "App":
        return occurs_const(term[1], name) or occurs_const(term[2], name)
    if k == "Lam" or k == "Pi":
        return occurs_const(term[2], name) or occurs_const(term[3], name)
    if k == "Let":
        return occurs_const(term[2], name) or occurs_const(term[3], name) or occurs_const(term[4], name)
    return False


def term_eq(t1, t2):
    if t1 is t2:
        return True
    if t1[0] != t2[0]:
        return False
    k = t1[0]
    if k == "Sort" or k == "BVar":
        return t1[1] == t2[1]
    if k == "FVar":
        return t1[1] == t2[1]
    if k == "Const":
        return t1[1] == t2[1] and t1[2] == t2[2]
    if k == "App":
        return term_eq(t1[1], t2[1]) and term_eq(t1[2], t2[2])
    if k == "Lam" or k == "Pi":
        return term_eq(t1[2], t2[2]) and term_eq(t1[3], t2[3])
    if k == "Let":
        return term_eq(t1[2], t2[2]) and term_eq(t1[3], t2[3]) and term_eq(t1[4], t2[4])
    return False


def collect_spine(term):
    args = []
    cur = term
    while cur[0] == "App":
        args.append(cur[2])
        cur = cur[1]
    args.reverse()
    return cur, args


def mk_apps(head, args):
    cur = head
    for a in args:
        cur = mk_app(cur, a)
    return cur


class CtorInfo:
    def __init__(self, name, ind_name, ctor_idx, ty, num_fields, rec_fields):
        self.name = name
        self.ind_name = ind_name
        self.ctor_idx = ctor_idx
        self.ty = ty
        self.num_fields = num_fields
        self.rec_fields = rec_fields


class IndInfo:
    def __init__(self, name, ty, num_params, num_indices, sort_level, allow_large_elim, ctors):
        self.name = name
        self.ty = ty
        self.num_params = num_params
        self.num_indices = num_indices
        self.sort_level = sort_level
        self.allow_large_elim = allow_large_elim
        self.ctors = ctors


class Kernel:
    def __init__(self):
        self.decls = {}
        self.inductives = {}
        self.rec_cache = {}
        self.next_fvar = 1
        self.fuel = 500000
        self.def_counter = 0

    def reset_fuel(self):
        self.fuel = 500000

    def consume_fuel(self):
        self.fuel -= 1
        if self.fuel <= 0:
            raise CicError("kernel fuel exhausted")

    def fresh_fv(self):
        fid = self.next_fvar
        self.next_fvar += 1
        return fid

    def build_recursor_type(self, ind_name, motive_level):
        if motive_level < 0 or motive_level > MAX_UNIV_LEVEL:
            raise CicError(f"recursor universe level out of bounds: {motive_level}")
        ind = self.inductives[ind_name]
        if ind.sort_level == 0 and not ind.allow_large_elim and motive_level > 0:
            raise CicError(
                f"large elimination from non-subsingleton Prop inductive '{ind_name}' into Sort {motive_level} is forbidden"
            )
        key = (ind_name, motive_level)
        if key in self.rec_cache:
            return self.rec_cache[key]

        ctx = {}
        params = []
        cur = ind.ty
        for _ in range(ind.num_params):
            cur = self.whnf(ctx, cur, True)
            if cur[0] != "Pi":
                raise CicError("internal error: expected Pi for inductive param")
            fid = self.fresh_fv()
            fv = mk_fvar(fid, cur[1])
            ctx[fid] = (cur[2], None)
            params.append((fid, cur[1], cur[2], fv))
            cur = subst_bvar(cur[3], 0, fv)

        indices = []
        for _ in range(ind.num_indices):
            cur = self.whnf(ctx, cur, True)
            if cur[0] != "Pi":
                raise CicError("internal error: expected Pi for inductive index")
            fid = self.fresh_fv()
            fv = mk_fvar(fid, cur[1])
            ctx[fid] = (cur[2], None)
            indices.append((fid, cur[1], cur[2], fv))
            cur = subst_bvar(cur[3], 0, fv)

        param_fvs = [p[3] for p in params]
        idx_fvs = [ix[3] for ix in indices]
        major_ty = mk_apps(mk_const(ind.name, 0), param_fvs + idx_fvs)

        motive_ty = mk_pi("t", major_ty, lift(mk_sort(motive_level), 0, 1))
        for fid, nm, ity, _ in reversed(indices):
            motive_ty = mk_pi(nm, ity, abstract_fvar(motive_ty, fid, 0))

        motive_fid = self.fresh_fv()
        motive_fv = mk_fvar(motive_fid, "motive")

        minor_tys = []
        for ctor in ind.ctors:
            cctx = dict(ctx)
            cty = ctor.ty
            for _, _, _, pfv in params:
                cty = self.whnf(cctx, cty, True)
                if cty[0] != "Pi":
                    raise CicError("internal error: expected Pi for constructor param")
                cty = subst_bvar(cty[3], 0, pfv)
            fields = []
            for _ in range(ctor.num_fields):
                cty = self.whnf(cctx, cty, True)
                if cty[0] != "Pi":
                    raise CicError("internal error: expected Pi for constructor field")
                fid = self.fresh_fv()
                fv = mk_fvar(fid, cty[1])
                cctx[fid] = (cty[2], None)
                fields.append((fid, cty[1], cty[2], fv))
                cty = subst_bvar(cty[3], 0, fv)

            ret_w = self.whnf(cctx, cty, True)
            _, ret_args = collect_spine(ret_w)
            ctor_app = mk_apps(mk_const(ctor.name, 0), param_fvs + [f[3] for f in fields])
            minor_body = mk_apps(motive_fv, ret_args[ind.num_params :] + [ctor_app])

            ih_tys = []
            for field_idx, arity in ctor.rec_fields:
                _, _, fty, fterm = fields[field_idx]
                rctx = dict(cctx)
                cur_f = fty
                rargs = []
                for _ in range(arity):
                    cur_f = self.whnf(rctx, cur_f, True)
                    if cur_f[0] != "Pi":
                        raise CicError("internal error: expected Pi for recursive field arg")
                    afid = self.fresh_fv()
                    afv = mk_fvar(afid, cur_f[1])
                    rctx[afid] = (cur_f[2], None)
                    rargs.append((afid, cur_f[1], cur_f[2], afv))
                    cur_f = subst_bvar(cur_f[3], 0, afv)
                f_end = self.whnf(rctx, cur_f, True)
                _, f_end_args = collect_spine(f_end)
                ih_ty = mk_apps(motive_fv, f_end_args[ind.num_params :] + [mk_apps(fterm, [a[3] for a in rargs])])
                for afid, anm, aty, _ in reversed(rargs):
                    ih_ty = mk_pi(anm, aty, abstract_fvar(ih_ty, afid, 0))
                ih_tys.append(ih_ty)

            for iht in reversed(ih_tys):
                minor_body = mk_pi("ih", iht, lift(minor_body, 0, 1))
            for fid, fnm, fty, _ in reversed(fields):
                minor_body = mk_pi(fnm, fty, abstract_fvar(minor_body, fid, 0))
            minor_tys.append((ctor.name, minor_body))

        major_fid = self.fresh_fv()
        major_fv = mk_fvar(major_fid, "t")
        res_ty = mk_apps(motive_fv, idx_fvs + [major_fv])
        res_ty = mk_pi("t", major_ty, abstract_fvar(res_ty, major_fid, 0))
        for fid, nm, ity, _ in reversed(indices):
            res_ty = mk_pi(nm, ity, abstract_fvar(res_ty, fid, 0))
        for mnm, mty in reversed(minor_tys):
            res_ty = mk_pi(mnm, mty, lift(res_ty, 0, 1))
        res_ty = mk_pi("motive", motive_ty, abstract_fvar(res_ty, motive_fid, 0))
        for fid, nm, pty, _ in reversed(params):
            res_ty = mk_pi(nm, pty, abstract_fvar(res_ty, fid, 0))

        self.rec_cache[key] = res_ty
        return res_ty

    def iota_reduce(self, ctx, head, ind_name, args, allow_delta, depth):
        ind = self.inductives[ind_name]
        major_pos = ind.num_params + 1 + len(ind.ctors) + ind.num_indices
        if len(args) <= major_pos:
            return None
        major_w = self.whnf(ctx, args[major_pos], allow_delta, depth + 1)
        m_head, m_args = collect_spine(major_w)
        if m_head[0] != "Const":
            return None
        decl = self.decls.get(m_head[1])
        if decl is None or decl[0] != "Ctor" or decl[2] != ind_name:
            return None
        ctor_idx = decl[3]
        ctor = ind.ctors[ctor_idx]
        if len(m_args) != ind.num_params + ctor.num_fields:
            return None

        minor_pos = ind.num_params + 1 + ctor_idx
        fields = m_args[ind.num_params :]
        res = mk_apps(args[minor_pos], fields)

        if ctor.rec_fields:
            cty = ctor.ty
            for p_arg in args[: ind.num_params]:
                cty = self.whnf(ctx, cty, True, depth + 1)
                if cty[0] != "Pi":
                    raise CicError("internal error: expected Pi for constructor param in iota_reduce")
                cty = subst_bvar(cty[3], 0, p_arg)
            inst_fld_tys = []
            for f_arg in fields:
                cty = self.whnf(ctx, cty, True, depth + 1)
                if cty[0] != "Pi":
                    raise CicError("internal error: expected Pi for constructor field in iota_reduce")
                inst_fld_tys.append(cty[2])
                cty = subst_bvar(cty[3], 0, f_arg)

            rec_prefix = mk_apps(head, args[: ind.num_params + 1 + len(ind.ctors)])
            for field_idx, arity in ctor.rec_fields:
                f_arg = fields[field_idx]
                cur_f = inst_fld_tys[field_idx]
                rctx = dict(ctx)
                rargs = []
                for _ in range(arity):
                    cur_f = self.whnf(rctx, cur_f, True, depth + 1)
                    if cur_f[0] != "Pi":
                        raise CicError("internal error: expected Pi for recursive field arg in iota_reduce")
                    afid = self.fresh_fv()
                    afv = mk_fvar(afid, cur_f[1])
                    rctx[afid] = (cur_f[2], None)
                    rargs.append((afid, cur_f[1], cur_f[2], afv))
                    cur_f = subst_bvar(cur_f[3], 0, afv)
                f_end = self.whnf(rctx, cur_f, True, depth + 1)
                _, f_end_args = collect_spine(f_end)
                ih_term = mk_apps(rec_prefix, f_end_args[ind.num_params :] + [mk_apps(f_arg, [a[3] for a in rargs])])
                for afid, anm, aty, _ in reversed(rargs):
                    ih_term = mk_lam(anm, aty, abstract_fvar(ih_term, afid, 0))
                res = mk_app(res, ih_term)

        return mk_apps(res, args[major_pos + 1 :])

    def whnf(self, ctx, term, allow_delta=True, depth=0):
        if depth > 256:
            raise CicError("whnf recursion depth exceeded")
        cur = term
        while True:
            self.consume_fuel()
            head, args = collect_spine(cur)
            k = head[0]
            if k == "Let":
                cur = mk_apps(subst_bvar(head[4], 0, head[3]), args)
            elif k == "Lam" and args:
                cur = mk_apps(subst_bvar(head[3], 0, args[0]), args[1:])
            elif k == "FVar":
                entry = ctx.get(head[1])
                if entry is not None and entry[1] is not None:
                    cur = mk_apps(entry[1], args)
                else:
                    return cur
            elif k == "Const":
                decl = self.decls.get(head[1])
                if decl is None:
                    return cur
                if decl[0] == "Def" and allow_delta:
                    cur = mk_apps(decl[2], args)
                elif decl[0] == "Recursor":
                    reduced = self.iota_reduce(ctx, head, decl[1], args, allow_delta, depth)
                    if reduced is not None:
                        cur = reduced
                    else:
                        return cur
                else:
                    return cur
            else:
                return cur

    def infer_sort(self, ctx, term, check=True, depth=0):
        ty = self.infer_type(ctx, term, check, depth + 1)
        w = self.whnf(ctx, ty, True, depth + 1)
        if w[0] != "Sort":
            raise CicError(f"expected Sort, got {w[0]}")
        return w[1]

    def infer_type(self, ctx, term, check=True, depth=0):
        self.consume_fuel()
        if depth > 256:
            raise CicError("typecheck recursion depth exceeded")
        k = term[0]
        if k == "Sort":
            if term[1] < 0 or term[1] > MAX_UNIV_LEVEL:
                raise CicError(f"Sort universe level out of bounds: {term[1]}")
            return mk_sort(term[1] + 1)
        if k == "BVar":
            raise CicError(f"unbound BVar({term[1]})")
        if k == "FVar":
            entry = ctx.get(term[1])
            if entry is None:
                raise CicError(f"unbound FVar({term[1]})")
            return entry[0]
        if k == "Const":
            decl = self.decls.get(term[1])
            if decl is None:
                raise CicError(f"unknown constant '{term[1]}'")
            if decl[0] == "Recursor":
                return self.build_recursor_type(decl[1], term[2])
            if term[2] != 0:
                raise CicError(f"non-zero universe level on non-recursor '{term[1]}'")
            return decl[1]
        if k == "App":
            fn_ty = self.infer_type(ctx, term[1], check, depth + 1)
            fn_ty_w = self.whnf(ctx, fn_ty, True, depth + 1)
            if fn_ty_w[0] != "Pi":
                raise CicError(f"application expects Pi type, got {fn_ty_w[0]}")
            if check:
                arg_ty = self.infer_type(ctx, term[2], True, depth + 1)
                if not self.is_def_eq(ctx, arg_ty, fn_ty_w[2], depth + 1):
                    raise CicError("argument type mismatch in application")
            return subst_bvar(fn_ty_w[3], 0, term[2])
        if k == "Lam":
            if check:
                self.infer_sort(ctx, term[2], True, depth + 1)
            fid = self.fresh_fv()
            fv = mk_fvar(fid, term[1])
            ctx[fid] = (term[2], None)
            try:
                body_ty = self.infer_type(ctx, subst_bvar(term[3], 0, fv), check, depth + 1)
            finally:
                del ctx[fid]
            return mk_pi(term[1], term[2], abstract_fvar(body_ty, fid, 0))
        if k == "Pi":
            dom_u = self.infer_sort(ctx, term[2], check, depth + 1)
            fid = self.fresh_fv()
            fv = mk_fvar(fid, term[1])
            ctx[fid] = (term[2], None)
            try:
                cod_u = self.infer_sort(ctx, subst_bvar(term[3], 0, fv), check, depth + 1)
            finally:
                del ctx[fid]
            return mk_sort(0 if cod_u == 0 else max(dom_u, cod_u))
        if k == "Let":
            if check:
                self.infer_sort(ctx, term[2], True, depth + 1)
                val_ty = self.infer_type(ctx, term[3], True, depth + 1)
                if not self.is_def_eq(ctx, val_ty, term[2], depth + 1):
                    raise CicError("let value does not match declared type")
            fid = self.fresh_fv()
            fv = mk_fvar(fid, term[1])
            ctx[fid] = (term[2], term[3])
            try:
                body_ty = self.infer_type(ctx, subst_bvar(term[4], 0, fv), check, depth + 1)
            finally:
                del ctx[fid]
            return subst_fvar(body_ty, fid, term[3], 0)
        raise CicError(f"unknown term kind {k}")

    def is_proof_irrel(self, ctx, t1, t2, depth):
        if t1[0] in ("Sort", "Pi") or t2[0] in ("Sort", "Pi"):
            return False
        try:
            ty1 = self.infer_type(ctx, t1, False, depth + 1)
            s1 = self.infer_sort(ctx, ty1, False, depth + 1)
            if s1 != 0:
                return False
            ty2 = self.infer_type(ctx, t2, False, depth + 1)
        except CicError:
            return False
        return self.is_def_eq(ctx, ty1, ty2, depth + 1)

    def def_height(self, head):
        if head[0] != "Const":
            return -1
        d = self.decls.get(head[1])
        if d is not None and d[0] == "Def":
            return d[3]
        return -1

    def unfold_one(self, term):
        head, args = collect_spine(term)
        if head[0] != "Const":
            return None
        d = self.decls.get(head[1])
        if d is not None and d[0] == "Def":
            return mk_apps(d[2], args)
        return None

    def is_def_eq_eta(self, ctx, lam_t, other_t, depth):
        try:
            oty = self.infer_type(ctx, other_t, False, depth + 1)
            oty_w = self.whnf(ctx, oty, True, depth + 1)
        except CicError:
            return False
        if oty_w[0] != "Pi":
            return False
        if not self.is_def_eq(ctx, lam_t[2], oty_w[2], depth + 1):
            return False
        fid = self.fresh_fv()
        fv = mk_fvar(fid, lam_t[1])
        ctx[fid] = (lam_t[2], None)
        try:
            return self.is_def_eq(ctx, subst_bvar(lam_t[3], 0, fv), mk_app(other_t, fv), depth + 1)
        finally:
            del ctx[fid]

    def is_def_eq(self, ctx, t1, t2, depth=0):
        self.consume_fuel()
        if depth > 256:
            raise CicError("is_def_eq recursion depth exceeded")
        if term_eq(t1, t2):
            return True
        if self.is_proof_irrel(ctx, t1, t2, depth + 1):
            return True

        w1 = self.whnf(ctx, t1, False, depth + 1)
        w2 = self.whnf(ctx, t2, False, depth + 1)
        if term_eq(w1, w2):
            return True

        k1, k2 = w1[0], w2[0]
        if k1 == "Sort" and k2 == "Sort":
            return w1[1] == w2[1]
        if k1 == "FVar" and k2 == "FVar":
            return w1[1] == w2[1]
        if k1 == "Pi" and k2 == "Pi":
            if not self.is_def_eq(ctx, w1[2], w2[2], depth + 1):
                return False
            fid = self.fresh_fv()
            fv = mk_fvar(fid, w1[1])
            ctx[fid] = (w1[2], None)
            try:
                return self.is_def_eq(ctx, subst_bvar(w1[3], 0, fv), subst_bvar(w2[3], 0, fv), depth + 1)
            finally:
                del ctx[fid]
        if k1 == "Lam" and k2 == "Lam":
            if not self.is_def_eq(ctx, w1[2], w2[2], depth + 1):
                return False
            fid = self.fresh_fv()
            fv = mk_fvar(fid, w1[1])
            ctx[fid] = (w1[2], None)
            try:
                return self.is_def_eq(ctx, subst_bvar(w1[3], 0, fv), subst_bvar(w2[3], 0, fv), depth + 1)
            finally:
                del ctx[fid]
        if k1 == "Lam" and k2 != "Lam":
            if self.is_def_eq_eta(ctx, w1, w2, depth + 1):
                return True
        if k2 == "Lam" and k1 != "Lam":
            if self.is_def_eq_eta(ctx, w2, w1, depth + 1):
                return True

        h1, args1 = collect_spine(w1)
        h2, args2 = collect_spine(w2)
        if term_eq(h1, h2) and len(args1) == len(args2):
            if all(self.is_def_eq(ctx, a1, a2, depth + 1) for a1, a2 in zip(args1, args2)):
                return True

        dh1 = self.def_height(h1)
        dh2 = self.def_height(h2)
        if dh1 >= 0 or dh2 >= 0:
            if dh1 > dh2:
                return self.is_def_eq(ctx, self.unfold_one(w1), w2, depth + 1)
            if dh2 > dh1:
                return self.is_def_eq(ctx, w1, self.unfold_one(w2), depth + 1)
            return self.is_def_eq(ctx, self.unfold_one(w1), self.unfold_one(w2), depth + 1)

        fw1 = self.whnf(ctx, w1, True, depth + 1)
        fw2 = self.whnf(ctx, w2, True, depth + 1)
        if not term_eq(fw1, w1) or not term_eq(fw2, w2):
            return self.is_def_eq(ctx, fw1, fw2, depth + 1)

        if k1 == "App" and k2 == "App":
            return self.is_def_eq(ctx, w1[1], w2[1], depth + 1) and self.is_def_eq(ctx, w1[2], w2[2], depth + 1)
        return False

    def check_strictly_positive(self, ctx, ind_name, num_params, num_indices, param_fvs, ty, depth=0):
        if depth > 128:
            raise CicError("positivity check depth exceeded")
        w = self.whnf(ctx, ty, True)
        if not occurs_const(w, ind_name):
            return (False, 0)
        if w[0] == "Pi":
            if occurs_const(w[2], ind_name):
                raise CicError(f"strict positivity violated: '{ind_name}' occurs negatively in domain")
            fid = self.fresh_fv()
            fv = mk_fvar(fid, w[1])
            ctx[fid] = (w[2], None)
            try:
                is_rec, arity = self.check_strictly_positive(
                    ctx, ind_name, num_params, num_indices, param_fvs, subst_bvar(w[3], 0, fv), depth + 1
                )
            finally:
                del ctx[fid]
            if not is_rec:
                raise CicError(f"strict positivity violated: '{ind_name}' must occur at head of codomain")
            return (True, arity + 1)
        head, args = collect_spine(w)
        if head[0] != "Const" or head[1] != ind_name:
            raise CicError(f"strict positivity violated: non-strictly-positive occurrence of '{ind_name}'")
        if len(args) != num_params + num_indices:
            raise CicError(f"recursive occurrence of '{ind_name}' has wrong arity")
        for i, arg in enumerate(args):
            if occurs_const(arg, ind_name):
                raise CicError(f"strict positivity violated: '{ind_name}' inside its own argument")
            if i < num_params and not self.is_def_eq(ctx, arg, param_fvs[i]):
                raise CicError(f"non-uniform parameter in recursive occurrence of '{ind_name}'")
        return (True, 0)

    def add_inductive(self, name, num_params, ind_ty, ctors_spec):
        self.reset_fuel()
        if not isinstance(name, str) or not name:
            raise CicError("invalid inductive name")
        if type(num_params) is not int or num_params < 0:
            raise CicError(f"invalid num_params for inductive '{name}'")
        rec_name = f"{name}.rec"
        if name in self.decls or rec_name in self.decls:
            raise CicError(f"duplicate declaration '{name}'")
        if not is_closed(ind_ty, 0):
            raise CicError(f"inductive '{name}' type is not closed")
        if occurs_const(ind_ty, name):
            raise CicError(f"inductive '{name}' type cannot reference itself")

        ctx = {}
        self.infer_sort(ctx, ind_ty, True)
        param_tys = []
        param_fvs = []
        cur = ind_ty
        for _ in range(num_params):
            cur = self.whnf(ctx, cur, True)
            if cur[0] != "Pi":
                raise CicError(f"inductive '{name}' has fewer Pi binders than num_params")
            fid = self.fresh_fv()
            fv = mk_fvar(fid, cur[1])
            ctx[fid] = (cur[2], None)
            param_tys.append(cur[2])
            param_fvs.append(fv)
            cur = subst_bvar(cur[3], 0, fv)

        param_ctx = dict(ctx)
        num_indices = 0
        while True:
            cur = self.whnf(ctx, cur, True)
            if cur[0] == "Pi":
                fid = self.fresh_fv()
                fv = mk_fvar(fid, cur[1])
                ctx[fid] = (cur[2], None)
                cur = subst_bvar(cur[3], 0, fv)
                num_indices += 1
            else:
                break
        if cur[0] != "Sort":
            raise CicError(f"inductive '{name}' must return a Sort")
        ind_level = cur[1]

        self.decls[name] = ("Inductive", ind_ty)
        ctor_infos = []
        try:
            allow_large = True
            if ind_level == 0 and len(ctors_spec) > 1:
                allow_large = False
            seen_ctors = set()
            for ci, (cname, cty) in enumerate(ctors_spec):
                if not isinstance(cname, str) or not cname:
                    raise CicError(f"invalid constructor name in '{name}'")
                if cname in self.decls or cname in seen_ctors or cname == rec_name:
                    raise CicError(f"duplicate constructor '{cname}'")
                seen_ctors.add(cname)
                if not is_closed(cty, 0):
                    raise CicError(f"constructor '{cname}' type is not closed")
                self.infer_sort({}, cty, True)

                cctx = dict(param_ctx)
                cur_c = cty
                for pp in range(num_params):
                    cur_c = self.whnf(cctx, cur_c, True)
                    if cur_c[0] != "Pi":
                        raise CicError(f"constructor '{cname}' missing param binder")
                    if not self.is_def_eq(cctx, cur_c[2], param_tys[pp]):
                        raise CicError(f"constructor '{cname}' param type mismatch")
                    cur_c = subst_bvar(cur_c[3], 0, param_fvs[pp])

                rec_fields = []
                fld_fids = []
                fld_sorts = []
                num_fields = 0
                while True:
                    cur_c = self.whnf(cctx, cur_c, True)
                    if cur_c[0] != "Pi":
                        break
                    f_sort = self.infer_sort(cctx, cur_c[2], True)
                    if ind_level > 0 and f_sort > ind_level:
                        raise CicError(
                            f"predicativity violation in constructor '{cname}': field sort {f_sort} > inductive sort {ind_level}"
                        )
                    is_rec, arity = self.check_strictly_positive(
                        cctx, name, num_params, num_indices, param_fvs, cur_c[2]
                    )
                    if is_rec:
                        rec_fields.append((num_fields, arity))
                    fid = self.fresh_fv()
                    fv = mk_fvar(fid, cur_c[1])
                    cctx[fid] = (cur_c[2], None)
                    fld_fids.append(fid)
                    fld_sorts.append(f_sort)
                    cur_c = subst_bvar(cur_c[3], 0, fv)
                    num_fields += 1

                ret_w = self.whnf(cctx, cur_c, True)
                rhead, rargs = collect_spine(ret_w)
                if rhead[0] != "Const" or rhead[1] != name or len(rargs) != num_params + num_indices:
                    raise CicError(f"constructor '{cname}' return type must be '{name}' applied to params and indices")
                for ai, rarg in enumerate(rargs):
                    if occurs_const(rarg, name):
                        raise CicError(f"constructor '{cname}' return arg references '{name}'")
                    if ai < num_params and not self.is_def_eq(cctx, rarg, param_fvs[ai]):
                        raise CicError(f"constructor '{cname}' return param mismatch")

                if ind_level == 0 and len(ctors_spec) == 1:
                    for fj in range(num_fields):
                        if fld_sorts[fj] != 0:
                            matched = False
                            for ri in range(num_indices):
                                rw = self.whnf(cctx, rargs[num_params + ri], True)
                                if rw[0] == "FVar" and rw[1] == fld_fids[fj]:
                                    matched = True
                                    break
                            if not matched:
                                allow_large = False

                ctor_infos.append(CtorInfo(cname, name, ci, cty, num_fields, rec_fields))

            ind_info = IndInfo(name, ind_ty, num_params, num_indices, ind_level, allow_large, ctor_infos)
            self.inductives[name] = ind_info
            for ci, cinfo in enumerate(ctor_infos):
                self.decls[cinfo.name] = ("Ctor", cinfo.ty, name, ci)
            self.decls[rec_name] = ("Recursor", name)
            self.build_recursor_type(name, 0)
        except Exception:
            self.decls.pop(name, None)
            self.decls.pop(rec_name, None)
            for c in ctor_infos:
                self.decls.pop(c.name, None)
            self.inductives.pop(name, None)
            self.rec_cache.pop((name, 0), None)
            raise

    def add_axiom(self, name, ty):
        self.reset_fuel()
        if not isinstance(name, str) or not name or name in self.decls:
            raise CicError(f"invalid or duplicate axiom '{name}'")
        if not is_closed(ty, 0):
            raise CicError(f"axiom '{name}' type is not closed")
        self.infer_sort({}, ty, True)
        self.decls[name] = ("Axiom", ty)

    def add_def(self, name, ty, val):
        self.reset_fuel()
        if not isinstance(name, str) or not name or name in self.decls:
            raise CicError(f"invalid or duplicate def '{name}'")
        if not is_closed(ty, 0) or not is_closed(val, 0):
            raise CicError(f"def '{name}' type or value is not closed")
        self.infer_sort({}, ty, True)
        inferred = self.infer_type({}, val, True)
        if not self.is_def_eq({}, inferred, ty):
            raise CicError(f"def '{name}' value does not match declared type")
        self.def_counter += 1
        self.decls[name] = ("Def", ty, val, self.def_counter)

    def add_theorem(self, name, ty, proof):
        self.reset_fuel()
        if not isinstance(name, str) or not name or name in self.decls:
            raise CicError(f"invalid or duplicate theorem '{name}'")
        if not is_closed(ty, 0) or not is_closed(proof, 0):
            raise CicError(f"theorem '{name}' type or proof is not closed")
        self.infer_sort({}, ty, True)
        inferred = self.infer_type({}, proof, True)
        if not self.is_def_eq({}, inferred, ty):
            raise CicError(f"theorem '{name}' proof does not match declared type")
        self.decls[name] = ("Theorem", ty, proof)

    def _check_canonical_axiom(self, cname, expected_ty):
        d = self.decls.get(cname)
        if d is None or d[0] != "Axiom":
            raise CicError(f"numeric reflection: '{cname}' must be a declared axiom")
        if not self.is_def_eq({}, d[1], expected_ty):
            raise CicError(f"numeric reflection: axiom '{cname}' has unexpected type")

    def _check_canonical_pos_z_real(self):
        pos_ind = self.inductives.get("Pos")
        if pos_ind is None or pos_ind.num_params != 0 or pos_ind.num_indices != 0 or pos_ind.sort_level != 1 or len(pos_ind.ctors) != 3:
            raise CicError("numeric reflection: invalid or missing Pos inductive")
        pos_c = mk_const("Pos", 0)
        pos_to_pos = mk_pi("_", pos_c, pos_c)
        pos_ctors = {c.name: c.ty for c in pos_ind.ctors}
        if set(pos_ctors.keys()) != {"Pos.xH", "Pos.xO", "Pos.xI"}:
            raise CicError("numeric reflection: Pos constructors must be Pos.xH, Pos.xO, Pos.xI")
        if not self.is_def_eq({}, pos_ctors["Pos.xH"], pos_c):
            raise CicError("numeric reflection: Pos.xH type mismatch")
        if not self.is_def_eq({}, pos_ctors["Pos.xO"], pos_to_pos):
            raise CicError("numeric reflection: Pos.xO type mismatch")
        if not self.is_def_eq({}, pos_ctors["Pos.xI"], pos_to_pos):
            raise CicError("numeric reflection: Pos.xI type mismatch")

        z_ind = self.inductives.get("Z")
        if z_ind is None or z_ind.num_params != 0 or z_ind.num_indices != 0 or z_ind.sort_level != 1 or len(z_ind.ctors) != 3:
            raise CicError("numeric reflection: invalid or missing Z inductive")
        z_c = mk_const("Z", 0)
        pos_to_z = mk_pi("_", pos_c, z_c)
        z_ctors = {c.name: c.ty for c in z_ind.ctors}
        if set(z_ctors.keys()) != {"Z.Z0", "Z.Zpos", "Z.Zneg"}:
            raise CicError("numeric reflection: Z constructors must be Z.Z0, Z.Zpos, Z.Zneg")
        if not self.is_def_eq({}, z_ctors["Z.Z0"], z_c):
            raise CicError("numeric reflection: Z.Z0 type mismatch")
        if not self.is_def_eq({}, z_ctors["Z.Zpos"], pos_to_z):
            raise CicError("numeric reflection: Z.Zpos type mismatch")
        if not self.is_def_eq({}, z_ctors["Z.Zneg"], pos_to_z):
            raise CicError("numeric reflection: Z.Zneg type mismatch")

        self._check_canonical_axiom("Real", mk_sort(1))
        real_c = mk_const("Real", 0)
        rrat_ty = mk_pi("_", z_c, mk_pi("_", pos_c, real_c))
        self._check_canonical_axiom("Rrat", rrat_ty)
        rrel_ty = mk_pi("_", real_c, mk_pi("_", real_c, mk_sort(0)))
        self._check_canonical_axiom("Rle", rrel_ty)

    def _check_canonical_and(self):
        and_ind = self.inductives.get("And")
        if and_ind is None or and_ind.num_params != 2 or and_ind.num_indices != 0 or and_ind.sort_level != 0 or len(and_ind.ctors) != 1:
            raise CicError("numeric reflection: invalid or missing And inductive")
        s0 = mk_sort(0)
        and_ty = mk_pi("_", s0, mk_pi("_", s0, s0))
        if not self.is_def_eq({}, and_ind.ty, and_ty):
            raise CicError("numeric reflection: And type mismatch")
        and_c = mk_const("And", 0)
        ret = mk_app(mk_app(and_c, mk_bvar(3)), mk_bvar(2))
        cty_exp = mk_pi("_", s0, mk_pi("_", s0, mk_pi("_", mk_bvar(1), mk_pi("_", mk_bvar(1), ret))))
        if not self.is_def_eq({}, and_ind.ctors[0].ty, cty_exp):
            raise CicError("numeric reflection: And constructor type mismatch")

    def _decode_pos(self, ctx, term, depth=0):
        if depth > 512:
            raise CicError("numeric reflection: Pos term exceeds max depth")
        w = self.whnf(ctx, term, True)
        head, args = collect_spine(w)
        if head[0] != "Const" or head[2] != 0:
            raise CicError("numeric reflection: expected Pos constructor")
        if head[1] == "Pos.xH" and len(args) == 0:
            return 1
        if head[1] == "Pos.xO" and len(args) == 1:
            return 2 * self._decode_pos(ctx, args[0], depth + 1)
        if head[1] == "Pos.xI" and len(args) == 1:
            return 2 * self._decode_pos(ctx, args[0], depth + 1) + 1
        raise CicError(f"numeric reflection: invalid Pos term '{head[1]}'")

    def _decode_z(self, ctx, term):
        w = self.whnf(ctx, term, True)
        head, args = collect_spine(w)
        if head[0] != "Const" or head[2] != 0:
            raise CicError("numeric reflection: expected Z constructor")
        if head[1] == "Z.Z0" and len(args) == 0:
            return 0
        if head[1] == "Z.Zpos" and len(args) == 1:
            return self._decode_pos(ctx, args[0], 0)
        if head[1] == "Z.Zneg" and len(args) == 1:
            return -self._decode_pos(ctx, args[0], 0)
        raise CicError(f"numeric reflection: invalid Z term '{head[1]}'")

    def _decode_rrat(self, ctx, term):
        w = self.whnf(ctx, term, True)
        head, args = collect_spine(w)
        if head[0] != "Const" or head[2] != 0 or head[1] != "Rrat" or len(args) != 2:
            raise CicError("numeric reflection: expected concrete Rrat term")
        zv = self._decode_z(ctx, args[0])
        pv = self._decode_pos(ctx, args[1], 0)
        if pv <= 0:
            raise CicError("numeric reflection: non-positive Pos denominator")
        return Fraction(zv, pv)

    def _rat_to_num_ast(self, q):
        n = q.numerator
        d = q.denominator
        if n == 0:
            return {"op": "rat", "val": "0"}
        if d == 1:
            if n > 0:
                return {"op": "rat", "val": str(n)}
            return {"op": "neg", "arg": {"op": "rat", "val": str(-n)}}
        if n > 0:
            num_ast = {"op": "rat", "val": str(n)}
        else:
            num_ast = {"op": "neg", "arg": {"op": "rat", "val": str(-n)}}
        return {"op": "div", "lhs": num_ast, "rhs": {"op": "rat", "val": str(d)}}

    def _cic_real_to_num_ast(self, ctx, var_fvs, term, depth=0):
        if depth > 256:
            raise CicError("numeric reflection: Real expression exceeds max depth")
        w = self.whnf(ctx, term, True)
        if w[0] == "FVar":
            for vi, vfv in enumerate(var_fvs):
                if vfv == w[1]:
                    return {"op": "var", "name": f"v{vi}"}
            raise CicError("numeric reflection: unbound or non-Real variable in expression")
        head, args = collect_spine(w)
        if head[0] != "Const" or head[2] != 0:
            raise CicError("numeric reflection: unsupported Real expression head")
        cname = head[1]
        real_c = mk_const("Real", 0)
        un_ty = mk_pi("_", real_c, real_c)
        bin_ty = mk_pi("_", real_c, un_ty)

        if cname == "Rrat" and len(args) == 2:
            return self._rat_to_num_ast(self._decode_rrat(ctx, w))
        if len(args) == 0 and cname in NULLARY_REAL_MAP:
            self._check_canonical_axiom(cname, real_c)
            return {"op": NULLARY_REAL_MAP[cname]}
        if len(args) == 1:
            if cname == "Rneg":
                self._check_canonical_axiom("Rneg", un_ty)
                return {"op": "neg", "arg": self._cic_real_to_num_ast(ctx, var_fvs, args[0], depth + 1)}
            if cname in UNARY_REAL_MAP:
                self._check_canonical_axiom(cname, un_ty)
                return {"op": UNARY_REAL_MAP[cname], "arg": self._cic_real_to_num_ast(ctx, var_fvs, args[0], depth + 1)}
        if len(args) == 2 and cname in BINARY_REAL_MAP:
            self._check_canonical_axiom(cname, bin_ty)
            return {
                "op": BINARY_REAL_MAP[cname],
                "lhs": self._cic_real_to_num_ast(ctx, var_fvs, args[0], depth + 1),
                "rhs": self._cic_real_to_num_ast(ctx, var_fvs, args[1], depth + 1),
            }
        raise CicError(f"numeric reflection: unsupported Real operator '{cname}' with arity {len(args)}")

    def _cic_bool_to_num_ast(self, ctx, var_fvs, term, depth=0):
        if depth > 256:
            raise CicError("numeric reflection: proposition exceeds max depth")
        w = self.whnf(ctx, term, True)
        head, args = collect_spine(w)
        if head[0] != "Const" or head[2] != 0 or len(args) != 2:
            raise CicError("numeric reflection: expected Rle, Rlt, or And proposition")
        cname = head[1]
        real_c = mk_const("Real", 0)
        rrel_ty = mk_pi("_", real_c, mk_pi("_", real_c, mk_sort(0)))
        if cname == "Rle":
            self._check_canonical_axiom("Rle", rrel_ty)
            return {
                "op": "le",
                "lhs": self._cic_real_to_num_ast(ctx, var_fvs, args[0], depth + 1),
                "rhs": self._cic_real_to_num_ast(ctx, var_fvs, args[1], depth + 1),
            }
        if cname == "Rlt":
            self._check_canonical_axiom("Rlt", rrel_ty)
            return {
                "op": "lt",
                "lhs": self._cic_real_to_num_ast(ctx, var_fvs, args[0], depth + 1),
                "rhs": self._cic_real_to_num_ast(ctx, var_fvs, args[1], depth + 1),
            }
        if cname == "And":
            self._check_canonical_and()
            return {
                "op": "and",
                "lhs": self._cic_bool_to_num_ast(ctx, var_fvs, args[0], depth + 1),
                "rhs": self._cic_bool_to_num_ast(ctx, var_fvs, args[1], depth + 1),
            }
        raise CicError(f"numeric reflection: unsupported proposition connective '{cname}'")

    def cic_goal_to_num_spec(self, goal_ty):
        self._check_canonical_pos_z_real()
        ctx = {}
        var_fvs = []
        var_domains = []
        cur = goal_ty

        while True:
            cur = self.whnf(ctx, cur, True)
            if cur[0] != "Pi":
                break
            dom_w = self.whnf(ctx, cur[2], True)
            if dom_w[0] != "Const" or dom_w[1] != "Real" or dom_w[2] != 0:
                break
            xfv = self.fresh_fv()
            xfvt = mk_fvar(xfv, cur[1])
            ctx[xfv] = (dom_w, None)
            after_x = subst_bvar(cur[3], 0, xfvt)

            w_lo = self.whnf(ctx, after_x, True)
            if w_lo[0] != "Pi":
                raise CicError("numeric reflection: expected lower bound 'Rle lo x'")
            lo_hyp = self.whnf(ctx, w_lo[2], True)
            lo_h, lo_args = collect_spine(lo_hyp)
            if lo_h[0] != "Const" or lo_h[1] != "Rle" or lo_h[2] != 0 or len(lo_args) != 2:
                raise CicError("numeric reflection: expected 'Rle lo x'")
            lo_rhs = self.whnf(ctx, lo_args[1], True)
            if lo_rhs[0] != "FVar" or lo_rhs[1] != xfv:
                raise CicError("numeric reflection: lower bound must constrain newly bound Real var")
            lo_q = self._decode_rrat(ctx, lo_args[0])
            hlo_fv = self.fresh_fv()
            ctx[hlo_fv] = (lo_hyp, None)
            after_lo = subst_bvar(w_lo[3], 0, mk_fvar(hlo_fv, w_lo[1]))

            w_hi = self.whnf(ctx, after_lo, True)
            if w_hi[0] != "Pi":
                raise CicError("numeric reflection: expected upper bound 'Rle x hi'")
            hi_hyp = self.whnf(ctx, w_hi[2], True)
            hi_h, hi_args = collect_spine(hi_hyp)
            if hi_h[0] != "Const" or hi_h[1] != "Rle" or hi_h[2] != 0 or len(hi_args) != 2:
                raise CicError("numeric reflection: expected 'Rle x hi'")
            hi_lhs = self.whnf(ctx, hi_args[0], True)
            if hi_lhs[0] != "FVar" or hi_lhs[1] != xfv:
                raise CicError("numeric reflection: upper bound must constrain newly bound Real var")
            hi_q = self._decode_rrat(ctx, hi_args[1])
            if lo_q > hi_q:
                raise CicError("numeric reflection: lower bound exceeds upper bound")
            hhi_fv = self.fresh_fv()
            ctx[hhi_fv] = (hi_hyp, None)
            cur = subst_bvar(w_hi[3], 0, mk_fvar(hhi_fv, w_hi[1]))

            var_fvs.append(xfv)
            var_domains.append((f"v{len(var_domains)}", lo_q, hi_q))

        if not var_fvs:
            raise CicError("numeric reflection: theorem must quantify at least one bounded Real variable")

        req_asts = []
        while True:
            cur = self.whnf(ctx, cur, True)
            if cur[0] != "Pi":
                break
            req_asts.append(self._cic_bool_to_num_ast(ctx, var_fvs, cur[2], 0))
            hfv = self.fresh_fv()
            ctx[hfv] = (cur[2], None)
            cur = subst_bvar(cur[3], 0, mk_fvar(hfv, cur[1]))

        if not req_asts:
            req_ast = {"op": "bool", "val": True}
        else:
            req_ast = req_asts[0]
            for ra in req_asts[1:]:
                req_ast = {"op": "and", "lhs": req_ast, "rhs": ra}

        ens_ast = self._cic_bool_to_num_ast(ctx, var_fvs, cur, 0)
        return var_domains, req_ast, ens_ast

    def add_numeric_theorem(self, name, ty, num_cert):
        self.reset_fuel()
        if not isinstance(name, str) or not name or name in self.decls:
            raise CicError(f"invalid or duplicate numeric_theorem '{name}'")
        if not is_closed(ty, 0):
            raise CicError(f"numeric_theorem '{name}' type is not closed")
        sort_u = self.infer_sort({}, ty, True)
        if sort_u != 0:
            raise CicError(f"numeric_theorem '{name}' must live in Prop (got Sort {sort_u})")
        if not isinstance(num_cert, dict):
            raise CicError(f"numeric_theorem '{name}' missing num_cert object")

        exp_vars, exp_req, exp_ens = self.cic_goal_to_num_spec(ty)

        if num_cert.get("format") != "koto-num-cert-v1":
            raise CicError(f"numeric_theorem '{name}': unsupported num_cert format")
        defs_raw = num_cert.get("defs")
        if defs_raw != []:
            raise CicError(f"numeric_theorem '{name}': reflected num_cert must have empty defs")
        if num_cert.get("declared_theorems") != 1:
            raise CicError(f"numeric_theorem '{name}': reflected num_cert must declare exactly 1 theorem")
        theorems = num_cert.get("theorems")
        if not isinstance(theorems, list) or len(theorems) != 1 or not isinstance(theorems[0], dict):
            raise CicError(f"numeric_theorem '{name}': reflected num_cert must contain exactly 1 theorem entry")
        thm = theorems[0]

        cert_vars = thm.get("vars")
        if not isinstance(cert_vars, list) or len(cert_vars) != len(exp_vars):
            raise CicError(f"numeric_theorem '{name}': num_cert variable count mismatch")
        for (ev_nm, ev_lo, ev_hi), cv in zip(exp_vars, cert_vars):
            if not isinstance(cv, dict) or cv.get("name") != ev_nm:
                raise CicError(f"numeric_theorem '{name}': num_cert variable name mismatch")
            clo = verify_num.parse_exact_rat(cv.get("lo"))
            chi = verify_num.parse_exact_rat(cv.get("hi"))
            if clo != ev_lo or chi != ev_hi:
                raise CicError(f"numeric_theorem '{name}': num_cert variable domain mismatch for '{ev_nm}'")

        if thm.get("requires") != exp_req:
            raise CicError(f"numeric_theorem '{name}': num_cert requires AST does not match CIC goal")
        if thm.get("ensures") != exp_ens:
            raise CicError(f"numeric_theorem '{name}': num_cert ensures AST does not match CIC goal")

        cross_verify_num_cert(name, num_cert)
        self.decls[name] = ("Theorem", ty, None)


def cross_verify_num_cert(name, num_cert):
    if hasattr(verify_num, "verify_cert_doc"):
        try:
            res = verify_num.verify_cert_doc(num_cert)
        except Exception as exc:
            raise CicError(f"numeric_theorem '{name}': num_cert failed verification ({exc})") from exc
        if isinstance(res, tuple):
            ok = bool(res[0])
            err = res[-1] if len(res) > 1 else "numeric certificate rejected"
            if not ok:
                raise CicError(f"numeric_theorem '{name}': num_cert failed verification ({err})")
        elif res is False:
            raise CicError(f"numeric_theorem '{name}': num_cert failed verification")
        return

    mod_name = num_cert.get("module")
    if not verify_num.is_ident(mod_name):
        raise CicError(f"numeric_theorem '{name}': invalid module name in num_cert")
    sqrt_bits = num_cert.get("sqrt_precision_bits")
    if not verify_num.is_int(sqrt_bits) or sqrt_bits < 16 or sqrt_bits > 512:
        raise CicError(f"numeric_theorem '{name}': invalid sqrt_precision_bits in num_cert")
    defs_map, err_defs = verify_num.validate_defs(num_cert.get("defs"))
    if defs_map is None:
        raise CicError(f"numeric_theorem '{name}': invalid defs in num_cert ({err_defs})")
    ok, _nodes, _leaves, err = verify_num.verify_theorem(num_cert["theorems"][0], defs_map, sqrt_bits)
    if not ok:
        raise CicError(f"numeric_theorem '{name}': num_cert failed independent verification ({err})")


def verify_cert_dict(data):
    if not isinstance(data, dict):
        raise CicError("certificate root must be a JSON object")
    if data.get("format") != "koto-cic-v1":
        raise CicError(f"unsupported certificate format: {data.get('format')!r}")
    mod = data.get("module")
    if not isinstance(mod, str):
        raise CicError("missing module name")
    decls = data.get("decls")
    if not isinstance(decls, list):
        raise CicError("missing decls array")

    kernel = Kernel()
    counts = {"inductive": 0, "axiom": 0, "def": 0, "theorem": 0, "numeric_theorem": 0}
    for idx, d in enumerate(decls):
        if not isinstance(d, dict):
            raise CicError(f"decl #{idx} must be an object")
        kind = d.get("kind")
        name = d.get("name")
        if kind == "inductive":
            ty = parse_term(d.get("type"))
            ctors_raw = d.get("ctors")
            if not isinstance(ctors_raw, list):
                raise CicError(f"inductive '{name}' missing ctors list")
            ctors_spec = []
            for c in ctors_raw:
                if not isinstance(c, dict):
                    raise CicError(f"inductive '{name}' has invalid ctor entry")
                ctors_spec.append((c.get("name"), parse_term(c.get("type"))))
            kernel.add_inductive(name, d.get("num_params"), ty, ctors_spec)
            counts["inductive"] += 1
        elif kind == "axiom":
            ty = parse_term(d.get("type"))
            kernel.add_axiom(name, ty)
            counts["axiom"] += 1
        elif kind == "def":
            ty = parse_term(d.get("type"))
            val = parse_term(d.get("value"))
            kernel.add_def(name, ty, val)
            counts["def"] += 1
        elif kind == "theorem":
            ty = parse_term(d.get("type"))
            proof = parse_term(d.get("proof"))
            kernel.add_theorem(name, ty, proof)
            counts["theorem"] += 1
        elif kind == "numeric_theorem":
            ty = parse_term(d.get("type"))
            num_cert = d.get("num_cert")
            kernel.add_numeric_theorem(name, ty, num_cert)
            counts["numeric_theorem"] += 1
        else:
            raise CicError(f"unknown decl kind {kind!r}")
    return mod, len(decls), counts


def main():
    if len(sys.argv) != 2:
        sys.stderr.write("Usage: python3 tools/verify_cic.py <cert.json | ->\n")
        return 2
    path = sys.argv[1]
    try:
        if path == "-":
            raw = sys.stdin.read()
        else:
            with open(path, "r", encoding="utf-8") as f:
                raw = f.read()
        data = json.loads(raw)
        mod, total, counts = verify_cert_dict(data)
        extra = ""
        if counts["numeric_theorem"] > 0:
            extra = f", {counts['numeric_theorem']} numeric_theorems"
        print(
            f"OK: verified {total} declarations "
            f"({counts['inductive']} inductives, {counts['axiom']} axioms, "
            f"{counts['def']} defs, {counts['theorem']} theorems{extra}) in module {mod}"
        )
        return 0
    except RecursionError:
        sys.stderr.write("FAIL: recursion limit exceeded\n")
        return 1
    except (CicError, json.JSONDecodeError, OSError) as exc:
        sys.stderr.write(f"FAIL: {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())
