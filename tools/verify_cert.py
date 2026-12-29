from fractions import Fraction
import json
import sys


INT_LIMIT = 1000000000000


def parse_sexpr_end(text, start):
    n = len(text)
    i = start
    while i < n and text[i] == " ":
        i += 1
    if i >= n:
        return -1
    if text[i] == "(":
        depth = 0
        while i < n:
            if text[i] == "(":
                depth += 1
            elif text[i] == ")":
                depth -= 1
                if depth == 0:
                    return i + 1
            i += 1
        return -1
    if text[i] == ")":
        return -1
    while i < n and text[i] not in (" ", "(", ")"):
        i += 1
    return i


def is_valid_single_sexpr(text):
    t = text.strip()
    if not t:
        return False
    return parse_sexpr_end(t, 0) == len(t)


def split_sexpr_elements(sexpr):
    t = sexpr.strip()
    if len(t) < 2 or t[0] != "(" or t[-1] != ")":
        return None
    if parse_sexpr_end(t, 0) != len(t):
        return None
    elems = []
    pos = 1
    end_inner = len(t) - 1
    while pos < end_inner:
        while pos < end_inner and t[pos] == " ":
            pos += 1
        if pos >= end_inner:
            break
        e = parse_sexpr_end(t, pos)
        if e < 0 or e > end_inner:
            return None
        elems.append(t[pos:e])
        pos = e
    return elems


def parse_sequent(goal_text):
    if not isinstance(goal_text, str):
        return None
    depth = 0
    n = len(goal_text)
    ts = -1
    for i in range(n - 1):
        ch = goal_text[i]
        if ch == "(":
            depth += 1
        elif ch == ")":
            if depth == 0:
                return None
            depth -= 1
        elif depth == 0 and goal_text[i : i + 2] == "|-":
            ts = i
            break
    if ts < 0:
        return None
    hyps_raw = goal_text[:ts].strip()
    concl_raw = goal_text[ts + 2 :].strip()
    if not is_valid_single_sexpr(concl_raw):
        return None
    hyps = []
    if hyps_raw:
        depth = 0
        seg_start = 0
        for i, ch in enumerate(hyps_raw):
            if ch == "(":
                depth += 1
            elif ch == ")":
                if depth == 0:
                    return None
                depth -= 1
            elif depth == 0 and ch == ";":
                seg = hyps_raw[seg_start:i].strip()
                if not is_valid_single_sexpr(seg):
                    return None
                hyps.append(seg)
                seg_start = i + 1
        if depth != 0:
            return None
        last_seg = hyps_raw[seg_start:].strip()
        if not is_valid_single_sexpr(last_seg):
            return None
        hyps.append(last_seg)
    return hyps, concl_raw


def unwrap_unary(sexpr, prefix):
    s = sexpr.strip()
    if not s.startswith(prefix) or not s.endswith(")"):
        return None
    if parse_sexpr_end(s, 0) != len(s):
        return None
    a0 = len(prefix)
    while a0 < len(s) and s[a0] == " ":
        a0 += 1
    a1 = parse_sexpr_end(s, a0)
    if a1 < 0 or s[a1:-1].strip() != "":
        return None
    return s[a0:a1]


def unpack_binary(sexpr, prefix):
    s = sexpr.strip()
    if not s.startswith(prefix) or not s.endswith(")"):
        return None
    if parse_sexpr_end(s, 0) != len(s):
        return None
    a0 = len(prefix)
    while a0 < len(s) and s[a0] == " ":
        a0 += 1
    a1 = parse_sexpr_end(s, a0)
    if a1 < 0:
        return None
    b0 = a1
    while b0 < len(s) and s[b0] == " ":
        b0 += 1
    b1 = parse_sexpr_end(s, b0)
    if b1 < 0 or s[b1:-1].strip() != "":
        return None
    return s[a0:a1], s[b0:b1]


def is_int(val):
    return isinstance(val, int) and not isinstance(val, bool)


def parse_i64_strict(text):
    t = text.strip()
    if not t:
        return None
    neg = False
    i = 0
    if t[0] == "-":
        neg = True
        i = 1
    if i >= len(t):
        return None
    for ch in t[i:]:
        if ch < "0" or ch > "9":
            return None
    val = int(t)
    if val < -INT_LIMIT or val > INT_LIMIT:
        return None
    return val


def is_valid_var_ident(text):
    if not text or text in ("true", "false", "_"):
        return False
    c0 = text[0]
    if not (("A" <= c0 <= "Z") or ("a" <= c0 <= "z") or c0 == "_"):
        return False
    for c in text[1:]:
        if not (("A" <= c <= "Z") or ("a" <= c <= "z") or ("0" <= c <= "9") or c == "_"):
            return False
    return True


def is_refl_conclusion(concl):
    c = concl.strip()
    if c == "true":
        return True
    pair = unpack_binary(c, "(= ")
    return pair is not None and pair[0] == pair[1]


def is_taut_conclusion(concl):
    c = concl.strip()
    if is_refl_conclusion(c):
        return True
    imp = unpack_binary(c, "(=> ")
    if imp is not None and imp[0] == imp[1]:
        return True
    disj = unpack_binary(c, "(or ")
    if disj is not None:
        lhs, rhs = disj
        if unwrap_unary(lhs, "(not ") == rhs or unwrap_unary(rhs, "(not ") == lhs:
            return True
    return False


def hyps_close_parsed(hyps, concl):
    c = concl.strip()
    hyp_set = set(hyps)
    if "false" in hyp_set or "(not true)" in hyp_set:
        return True
    if c and c in hyp_set:
        return True
    for h in hyps:
        ne_pair = unpack_binary(h, "(!= ")
        if ne_pair is not None and ne_pair[0] == ne_pair[1]:
            return True
        inner = unwrap_unary(h, "(not ")
        if inner is not None:
            if inner in hyp_set:
                return True
            eq_pair = unpack_binary(inner, "(= ")
            if eq_pair is not None and eq_pair[0] == eq_pair[1]:
                return True
    return False


def sexpr_contains_ident(sexpr, cand):
    t = sexpr.strip()
    if not t:
        return False
    if t[0] != "(":
        return t == cand
    els = split_sexpr_elements(t)
    if not els:
        return False
    hd = els[0]
    if hd in ("forall", "exists") and len(els) == 5:
        return els[1] == cand or sexpr_contains_ident(els[4], cand)
    if hd == "let" and len(els) == 4:
        return els[1] == cand or sexpr_contains_ident(els[2], cand) or sexpr_contains_ident(els[3], cand)
    if hd == "match" and len(els) >= 2:
        if sexpr_contains_ident(els[1], cand):
            return True
        for arm_s in els[2:]:
            ael = split_sexpr_elements(arm_s)
            if ael and len(ael) == 3:
                pel = split_sexpr_elements(ael[1])
                if pel and len(pel) >= 2:
                    if pel[0] == "ctor":
                        if any(bn == cand for bn in pel[2:]):
                            return True
                    elif pel[0] == "pat" and len(pel) == 2:
                        if sexpr_contains_ident(pel[1], cand):
                            return True
                if sexpr_contains_ident(ael[2], cand):
                    return True
        return False
    if hd in ("index", "prime_index") and len(els) == 3:
        return els[1] == cand or sexpr_contains_ident(els[2], cand)
    if hd in ("sum", "sum_prime") and len(els) == 2:
        return els[1] == cand
    if hd == cand:
        return True
    return any(sexpr_contains_ident(el, cand) for el in els[1:])


def sexpr_mentions_free_var(sexpr, cand):
    t = sexpr.strip()
    if not t:
        return False
    if t[0] != "(":
        return t == cand
    els = split_sexpr_elements(t)
    if not els:
        return False
    hd = els[0]
    if hd in ("forall", "exists") and len(els) == 5:
        if els[1] == cand:
            return False
        return sexpr_mentions_free_var(els[4], cand)
    if hd == "let" and len(els) == 4:
        if sexpr_mentions_free_var(els[2], cand):
            return True
        if els[1] == cand:
            return False
        return sexpr_mentions_free_var(els[3], cand)
    if hd == "match" and len(els) >= 2:
        if sexpr_mentions_free_var(els[1], cand):
            return True
        for arm_s in els[2:]:
            ael = split_sexpr_elements(arm_s)
            if ael and len(ael) == 3:
                shadowed = False
                pel = split_sexpr_elements(ael[1])
                if pel and len(pel) >= 2:
                    if pel[0] == "ctor":
                        if any(bn == cand for bn in pel[2:]):
                            shadowed = True
                    elif pel[0] == "pat" and len(pel) == 2:
                        if sexpr_mentions_free_var(pel[1], cand):
                            return True
                if not shadowed and sexpr_mentions_free_var(ael[2], cand):
                    return True
        return False
    if hd in ("index", "prime_index") and len(els) == 3:
        return sexpr_mentions_free_var(els[2], cand)
    if hd in ("sum", "sum_prime") and len(els) == 2:
        return False
    return any(sexpr_mentions_free_var(el, cand) for el in els[1:])


def subst_sexpr_var(sexpr, vname, repl):
    t = sexpr.strip()
    if not t:
        return ""
    if t[0] != "(":
        return repl if t == vname else t
    els = split_sexpr_elements(t)
    if not els:
        return t
    hd = els[0]
    if hd in ("forall", "exists") and len(els) == 5:
        if els[1] == vname:
            return t
        return f"({hd} {els[1]} {els[2]} {els[3]} {subst_sexpr_var(els[4], vname, repl)})"
    if hd == "let" and len(els) == 4:
        nve = subst_sexpr_var(els[2], vname, repl)
        nbd = els[3] if els[1] == vname else subst_sexpr_var(els[3], vname, repl)
        return f"(let {els[1]} {nve} {nbd})"
    if hd == "match" and len(els) >= 2:
        ns = subst_sexpr_var(els[1], vname, repl)
        arms_out = []
        for arm_s in els[2:]:
            ael = split_sexpr_elements(arm_s)
            if ael and len(ael) == 3:
                shadowed = False
                pat_out = ael[1]
                pel = split_sexpr_elements(ael[1])
                if pel and len(pel) >= 2:
                    if pel[0] == "ctor":
                        if any(bn == vname for bn in pel[2:]):
                            shadowed = True
                    elif pel[0] == "pat" and len(pel) == 2:
                        pat_out = f"(pat {subst_sexpr_var(pel[1], vname, repl)})"
                nb = ael[2] if shadowed else subst_sexpr_var(ael[2], vname, repl)
                arms_out.append(f"(arm {pat_out} {nb})")
        return f"(match {ns}" + "".join(" " + a for a in arms_out) + ")"
    if hd in ("index", "prime_index") and len(els) == 3:
        return f"({hd} {els[1]} {subst_sexpr_var(els[2], vname, repl)})"
    if hd in ("sum", "sum_prime") and len(els) == 2:
        return t
    return "(" + hd + "".join(" " + subst_sexpr_var(el, vname, repl) for el in els[1:]) + ")"


def subst_sexpr_subexpr(sexpr, from_s, to_s):
    t = sexpr.strip()
    if t == from_s:
        return to_s
    if not t or t[0] != "(":
        return t
    els = split_sexpr_elements(t)
    if not els:
        return t
    hd = els[0]
    if hd in ("forall", "exists") and len(els) == 5:
        if sexpr_mentions_free_var(from_s, els[1]) or sexpr_mentions_free_var(to_s, els[1]):
            return t
        return f"({hd} {els[1]} {els[2]} {els[3]} {subst_sexpr_subexpr(els[4], from_s, to_s)})"
    if hd == "let" and len(els) == 4:
        nve = subst_sexpr_subexpr(els[2], from_s, to_s)
        if sexpr_mentions_free_var(from_s, els[1]) or sexpr_mentions_free_var(to_s, els[1]):
            nbd = els[3]
        else:
            nbd = subst_sexpr_subexpr(els[3], from_s, to_s)
        return f"(let {els[1]} {nve} {nbd})"
    if hd == "match" and len(els) >= 2:
        ns = subst_sexpr_subexpr(els[1], from_s, to_s)
        arms_out = []
        for arm_s in els[2:]:
            ael = split_sexpr_elements(arm_s)
            if ael and len(ael) == 3:
                blocked = False
                pel = split_sexpr_elements(ael[1])
                if pel and len(pel) >= 2 and pel[0] == "ctor":
                    for bn in pel[2:]:
                        if sexpr_mentions_free_var(from_s, bn) or sexpr_mentions_free_var(to_s, bn):
                            blocked = True
                nb = ael[2] if blocked else subst_sexpr_subexpr(ael[2], from_s, to_s)
                arms_out.append(f"(arm {ael[1]} {nb})")
        return f"(match {ns}" + "".join(" " + a for a in arms_out) + ")"
    if hd in ("index", "prime_index") and len(els) == 3:
        return f"({hd} {els[1]} {subst_sexpr_subexpr(els[2], from_s, to_s)})"
    if hd in ("sum", "sum_prime") and len(els) == 2:
        return t
    return "(" + hd + "".join(" " + subst_sexpr_subexpr(el, from_s, to_s) for el in els[1:]) + ")"


def in_lim(val):
    return -INT_LIMIT <= val <= INT_LIMIT


def extract_sexpr_lin(sexpr, var_index, nvars):
    t = sexpr.strip()
    if not t:
        return None
    if t in var_index:
        cs = [0] * nvars
        cs[var_index[t]] = 1
        return cs, 0
    iv = parse_i64_strict(t)
    if iv is not None:
        return [0] * nvars, iv
    if t[0] != "(":
        return None
    els = split_sexpr_elements(t)
    if not els:
        return None
    if len(els) == 2 and els[0] == "-":
        inner = extract_sexpr_lin(els[1], var_index, nvars)
        if inner is None:
            return None
        cs, c0 = inner
        ncs = [-x for x in cs]
        nc0 = -c0
        if not in_lim(nc0) or any(not in_lim(x) for x in ncs):
            return None
        return ncs, nc0
    if len(els) == 3 and els[0] in ("+", "-", "*"):
        l = extract_sexpr_lin(els[1], var_index, nvars)
        r = extract_sexpr_lin(els[2], var_index, nvars)
        if l is None or r is None:
            return None
        lcs, lc0 = l
        rcs, rc0 = r
        if els[0] == "+":
            ncs = [lcs[i] + rcs[i] for i in range(nvars)]
            nc0 = lc0 + rc0
            if not in_lim(nc0) or any(not in_lim(x) for x in ncs):
                return None
            return ncs, nc0
        if els[0] == "-":
            ncs = [lcs[i] - rcs[i] for i in range(nvars)]
            nc0 = lc0 - rc0
            if not in_lim(nc0) or any(not in_lim(x) for x in ncs):
                return None
            return ncs, nc0
        l_const = all(x == 0 for x in lcs)
        r_const = all(x == 0 for x in rcs)
        if l_const:
            ncs = [lc0 * rcs[i] for i in range(nvars)]
            nc0 = lc0 * rc0
            if not in_lim(nc0) or any(not in_lim(x) for x in ncs):
                return None
            return ncs, nc0
        if r_const:
            ncs = [lcs[i] * rc0 for i in range(nvars)]
            nc0 = lc0 * rc0
            if not in_lim(nc0) or any(not in_lim(x) for x in ncs):
                return None
            return ncs, nc0
    return None


def make_le_row(lhs, rhs, slack):
    lcs, lc0 = lhs
    rcs, rc0 = rhs
    cs = [lcs[i] - rcs[i] for i in range(len(lcs))]
    b = rc0 - lc0 - slack
    if not in_lim(b) or any(not in_lim(x) for x in cs):
        return None
    return tuple(cs), b


def collect_allowed_farkas_rows(sexpr, want_true, var_index, nvars, out_set):
    t = sexpr.strip()
    inner = unwrap_unary(t, "(not ")
    if inner is not None:
        collect_allowed_farkas_rows(inner, not want_true, var_index, nvars, out_set)
        return
    els = split_sexpr_elements(t)
    if not els or len(els) != 3:
        return
    op, a_s, b_s = els
    if op == "and" and want_true:
        collect_allowed_farkas_rows(a_s, True, var_index, nvars, out_set)
        collect_allowed_farkas_rows(b_s, True, var_index, nvars, out_set)
        return
    if op == "or" and not want_true:
        collect_allowed_farkas_rows(a_s, False, var_index, nvars, out_set)
        collect_allowed_farkas_rows(b_s, False, var_index, nvars, out_set)
        return
    if op == "=>" and not want_true:
        collect_allowed_farkas_rows(a_s, True, var_index, nvars, out_set)
        collect_allowed_farkas_rows(b_s, False, var_index, nvars, out_set)
        return
    if op not in ("<", "<=", ">", ">=", "=", "!="):
        return
    la = extract_sexpr_lin(a_s, var_index, nvars)
    lb = extract_sexpr_lin(b_s, var_index, nvars)
    if la is None or lb is None:
        return
    rows = []
    if op == "<":
        rows.append(make_le_row(la, lb, 1) if want_true else make_le_row(lb, la, 0))
    elif op == "<=":
        rows.append(make_le_row(la, lb, 0) if want_true else make_le_row(lb, la, 1))
    elif op == ">":
        rows.append(make_le_row(lb, la, 1) if want_true else make_le_row(la, lb, 0))
    elif op == ">=":
        rows.append(make_le_row(lb, la, 0) if want_true else make_le_row(la, lb, 1))
    elif (op == "=" and want_true) or (op == "!=" and not want_true):
        rows.append(make_le_row(la, lb, 0))
        rows.append(make_le_row(lb, la, 0))
    for row in rows:
        if row is not None:
            out_set.add(row)


def verify_farkas_payload(farkas, hyps, concl):
    if not isinstance(farkas, dict):
        return False, "missing farkas object"
    nvars = farkas.get("nvars")
    var_names = farkas.get("vars")
    rows = farkas.get("rows")
    lambdas = farkas.get("lambdas")
    if not is_int(nvars) or nvars < 0:
        return False, "invalid nvars"
    if not isinstance(var_names, list) or len(var_names) != nvars:
        return False, "missing or mismatched farkas vars list"
    var_index = {}
    for idx, vn in enumerate(var_names):
        if not isinstance(vn, str) or vn != vn.strip() or not is_valid_single_sexpr(vn):
            return False, f"invalid farkas var_name[{idx}]"
        if parse_i64_strict(vn) is not None or vn.startswith("(+ ") or vn.startswith("(- ") or vn.startswith("(* "):
            return False, f"illegal arithmetic farkas var_name[{idx}] '{vn}'"
        if vn in var_index:
            return False, f"duplicate farkas var_name '{vn}'"
        var_index[vn] = idx

    if not isinstance(rows, list) or not isinstance(lambdas, list):
        return False, "rows and lambdas must be lists"
    if len(rows) == 0 or len(rows) != len(lambdas):
        return False, "mismatched or empty rows/lambdas"

    fracs = []
    for idx, lam in enumerate(lambdas):
        if not isinstance(lam, dict):
            return False, f"lambda[{idx}] is not an object"
        num = lam.get("num")
        den = lam.get("den")
        if not is_int(num) or not is_int(den) or den <= 0:
            return False, f"lambda[{idx}] has invalid num/den"
        if num < 0 or num > INT_LIMIT or den > INT_LIMIT:
            return False, f"lambda[{idx}] out of bounds ({num}/{den})"
        fracs.append(Fraction(num, den))

    for idx, row in enumerate(rows):
        if not isinstance(row, dict):
            return False, f"row[{idx}] is not an object"
        coeffs = row.get("coeffs")
        rhs = row.get("rhs")
        if not isinstance(coeffs, list) or len(coeffs) != nvars or not is_int(rhs) or not in_lim(rhs):
            return False, f"row[{idx}] has invalid coeffs or rhs"
        for c in coeffs:
            if not is_int(c) or not in_lim(c):
                return False, f"row[{idx}] has invalid coeff"

    for j in range(nvars):
        col_sum = Fraction(0, 1)
        for i, row in enumerate(rows):
            col_sum += fracs[i] * row["coeffs"][j]
        if col_sum != 0:
            return False, f"Farkas column {j} sum is {col_sum} != 0"

    rhs_sum = Fraction(0, 1)
    for i, row in enumerate(rows):
        rhs_sum += fracs[i] * row["rhs"]
    if rhs_sum >= 0:
        return False, f"Farkas rhs sum is {rhs_sum} >= 0"

    allowed = set()
    for h in hyps:
        collect_allowed_farkas_rows(h, True, var_index, nvars, allowed)
    collect_allowed_farkas_rows(concl, False, var_index, nvars, allowed)
    for idx, row in enumerate(rows):
        key = (tuple(row["coeffs"]), row["rhs"])
        if key not in allowed:
            return False, f"Farkas row[{idx}] is not derived from goal sequent"

    return True, ""


def matches_data_ctor_expr(tname, cname, sexpr, data_arities):
    expected = f"{tname}::{cname}"
    t = sexpr.strip()
    arity = None
    if data_arities is not None and tname in data_arities and cname in data_arities[tname]:
        arity = data_arities[tname][cname]
    if t[0:1] != "(":
        if arity is not None and arity != 0:
            return False
        return t == expected
    els = split_sexpr_elements(t)
    if not els or els[0] != expected:
        return False
    if arity is not None:
        return len(els) == arity + 1
    return len(els) >= 2


def verify_ctor_disjoint(hyps, detail, datas, data_arities, enums):
    if not (detail.startswith("data:") or detail.startswith("enum:")):
        return False, f"bad CtorDisjoint detail '{detail}'"
    is_data = detail.startswith("data:")
    parts = detail[5:].split(":", 1)
    if len(parts) != 2 or "!=" not in parts[1]:
        return False, f"malformed CtorDisjoint detail '{detail}'"
    tname, pair = parts
    lhs, rhs = pair.split("!=", 1)
    if not lhs or not rhs or lhs == rhs:
        return False, f"constructors not distinct in '{detail}'"
    table = datas if is_data else enums
    if tname not in table or lhs not in table[tname] or rhs not in table[tname]:
        return False, f"unknown type/constructor in '{detail}'"
    for h in hyps:
        els = split_sexpr_elements(h)
        if els and len(els) == 3 and els[0] == "=":
            a_s, b_s = els[1], els[2]
            if is_data:
                m12 = matches_data_ctor_expr(tname, lhs, a_s, data_arities) and matches_data_ctor_expr(tname, rhs, b_s, data_arities)
                m21 = matches_data_ctor_expr(tname, rhs, a_s, data_arities) and matches_data_ctor_expr(tname, lhs, b_s, data_arities)
                if m12 or m21:
                    return True, ""
            else:
                ev1 = f"{tname}::{lhs}"
                ev2 = f"{tname}::{rhs}"
                if (a_s == ev1 and b_s == ev2) or (a_s == ev2 and b_s == ev1):
                    return True, ""
    return False, f"CtorDisjoint '{detail}' not witnessed by equality hypothesis in goal"


def verify_ctor_pattern_term(dname, cname, term_s, hyps, concl, extra_forbid, datas, data_arities):
    if dname not in datas or cname not in datas[dname]:
        return False
    expected = f"{dname}::{cname}"
    arity = None
    if data_arities is not None and dname in data_arities and cname in data_arities[dname]:
        arity = data_arities[dname][cname]
    t = term_s.strip()
    if not t:
        return False
    if t[0] != "(":
        if arity is not None and arity != 0:
            return False
        return t == expected
    els = split_sexpr_elements(t)
    if not els or els[0] != expected:
        return False
    binders = els[1:]
    if arity is not None:
        if len(binders) != arity:
            return False
    elif len(binders) == 0:
        return False
    seen = set()
    for bn in binders:
        if not is_valid_var_ident(bn) or bn in seen:
            return False
        seen.add(bn)
        if extra_forbid and sexpr_contains_ident(extra_forbid, bn):
            return False
        if sexpr_contains_ident(concl, bn):
            return False
        if any(sexpr_contains_ident(h, bn) for h in hyps):
            return False
    return True


def looks_non_bool_term(sexpr):
    t = sexpr.strip()
    if parse_i64_strict(t) is not None:
        return True
    if any(t.startswith(p) for p in ("(+ ", "(- ", "(* ", "(/ ", "(% ")):
        return True
    if t and t[0] != "(" and "::" in t:
        return True
    if t.startswith("("):
        els = split_sexpr_elements(t)
        if els and "::" in els[0]:
            return True
    return False


def flatten_and(sexpr, out):
    els = split_sexpr_elements(sexpr)
    if els and len(els) == 3 and els[0] == "and":
        flatten_and(els[1], out)
        flatten_and(els[2], out)
        return
    out.append(sexpr.strip())


def verify_ctor_head_arity(head, arg_count, datas, data_arities):
    if "::" not in head:
        return False
    dn, cn = head.split("::", 1)
    if dn not in datas or cn not in datas[dn]:
        return False
    if data_arities is not None and dn in data_arities and cn in data_arities[dn]:
        return data_arities[dn][cn] == arg_count
    return arg_count >= 1


def verify_bool_taut_split(detail, hyps, concl, child_seqs, datas, data_arities):
    if detail == "and_right":
        els = split_sexpr_elements(concl)
        if not els or len(els) != 3 or els[0] != "and" or len(child_seqs) != 2:
            return False
        return child_seqs[0] == (hyps, els[1]) and child_seqs[1] == (hyps, els[2])
    if detail == "imp_right":
        els = split_sexpr_elements(concl)
        if not els or len(els) != 3 or els[0] != "=>" or len(child_seqs) != 1:
            return False
        return child_seqs[0] == (hyps + [els[1]], els[2])
    if detail == "or_right":
        els = split_sexpr_elements(concl)
        if not els or len(els) != 3 or els[0] != "or" or len(child_seqs) != 1:
            return False
        return child_seqs[0] == (hyps + [f"(not {els[1]})"], els[2])
    if detail == "not_right":
        inner = unwrap_unary(concl, "(not ")
        if inner is None or len(child_seqs) != 1:
            return False
        return child_seqs[0] == (hyps + [inner], "false")
    if detail == "ne_right":
        els = split_sexpr_elements(concl)
        if not els or len(els) != 3 or els[0] != "!=" or len(child_seqs) != 1:
            return False
        return child_seqs[0] == (hyps + [f"(= {els[1]} {els[2]})"], "false")
    if detail == "bool_eq_right":
        els = split_sexpr_elements(concl)
        if not els or len(els) != 3 or els[0] != "=" or len(child_seqs) != 2:
            return False
        if looks_non_bool_term(els[1]) or looks_non_bool_term(els[2]):
            return False
        return child_seqs[0] == (hyps + [els[1]], els[2]) and child_seqs[1] == (hyps + [els[2]], els[1])
    if detail == "ctor_eq_right":
        els = split_sexpr_elements(concl)
        if not els or len(els) != 3 or els[0] != "=" or len(child_seqs) != 1:
            return False
        la = split_sexpr_elements(els[1])
        lb = split_sexpr_elements(els[2])
        if not la or not lb or len(la) < 2 or len(la) != len(lb) or la[0] != lb[0]:
            return False
        if not verify_ctor_head_arity(la[0], len(la) - 1, datas, data_arities):
            return False
        expected = f"(= {la[1]} {lb[1]})"
        for k in range(2, len(la)):
            expected = f"(and {expected} (= {la[k]} {lb[k]}))"
        return child_seqs[0] == (hyps, expected)
    if detail == "congruence":
        if len(child_seqs) != 1:
            return False
        ch_hyps, ch_concl = child_seqs[0]
        if ch_concl != concl or len(ch_hyps) != len(hyps) + 1 or ch_hyps[:-1] != hyps:
            return False
        els = split_sexpr_elements(ch_hyps[-1])
        if not els or len(els) != 3 or els[0] != "=>":
            return False
        ce = split_sexpr_elements(els[2])
        if not ce or len(ce) != 3 or ce[0] != "=":
            return False
        la = split_sexpr_elements(ce[1])
        lb = split_sexpr_elements(ce[2])
        if not la or not lb or len(la) < 2 or len(la) != len(lb) or la[0] != lb[0]:
            return False
        if la[0] in ("let", "forall", "exists", "match", "arm", "ctor", "pat"):
            return False
        conjuncts = []
        flatten_and(els[1], conjuncts)
        cset = set(conjuncts)
        for k in range(1, len(la)):
            if la[k] != lb[k]:
                if f"(= {la[k]} {lb[k]})" not in cset and f"(= {lb[k]} {la[k]})" not in cset:
                    return False
        return True

    if ":" not in detail:
        return False
    rkind, idx_str = detail.split(":", 1)
    hidx = parse_i64_strict(idx_str)
    if hidx is None or hidx < 0 or hidx >= len(hyps):
        return False
    th = hyps[hidx]
    h_drop = hyps[:hidx] + hyps[hidx + 1 :]

    if rkind == "drop_true_left":
        return len(child_seqs) == 1 and th in ("true", "(not false)") and child_seqs[0] == (h_drop, concl)
    if rkind == "and_left":
        els = split_sexpr_elements(th)
        if not els or len(els) != 3 or els[0] != "and" or len(child_seqs) != 1:
            return False
        return child_seqs[0] == (h_drop + [els[1], els[2]], concl)
    if rkind == "or_left":
        els = split_sexpr_elements(th)
        if not els or len(els) != 3 or els[0] != "or" or len(child_seqs) != 2:
            return False
        return child_seqs[0] == (h_drop + [els[1]], concl) and child_seqs[1] == (h_drop + [els[2]], concl)
    if rkind == "imp_left":
        els = split_sexpr_elements(th)
        if not els or len(els) != 3 or els[0] != "=>" or len(child_seqs) != 2:
            return False
        return child_seqs[0] == (h_drop + [f"(not {els[1]})"], concl) and child_seqs[1] == (h_drop + [els[2]], concl)
    if rkind == "not_not_left":
        mid = unwrap_unary(th, "(not ")
        inner = unwrap_unary(mid, "(not ") if mid is not None else None
        return inner is not None and len(child_seqs) == 1 and child_seqs[0] == (h_drop + [inner], concl)
    if rkind == "not_and_left":
        inner = unwrap_unary(th, "(not ")
        els = split_sexpr_elements(inner) if inner is not None else None
        if not els or len(els) != 3 or els[0] != "and" or len(child_seqs) != 2:
            return False
        return (
            child_seqs[0] == (h_drop + [f"(not {els[1]})"], concl)
            and child_seqs[1] == (h_drop + [f"(not {els[2]})"], concl)
        )
    if rkind == "not_or_left":
        inner = unwrap_unary(th, "(not ")
        els = split_sexpr_elements(inner) if inner is not None else None
        if not els or len(els) != 3 or els[0] != "or" or len(child_seqs) != 1:
            return False
        return child_seqs[0] == (h_drop + [f"(not {els[1]})", f"(not {els[2]})"], concl)
    if rkind == "not_imp_left":
        inner = unwrap_unary(th, "(not ")
        els = split_sexpr_elements(inner) if inner is not None else None
        if not els or len(els) != 3 or els[0] != "=>" or len(child_seqs) != 1:
            return False
        return child_seqs[0] == (h_drop + [els[1], f"(not {els[2]})"], concl)
    if rkind == "not_ne_left":
        inner = unwrap_unary(th, "(not ")
        els = split_sexpr_elements(inner) if inner is not None else None
        if not els or len(els) != 3 or els[0] != "!=" or len(child_seqs) != 1:
            return False
        return child_seqs[0] == (h_drop + [f"(= {els[1]} {els[2]})"], concl)
    if rkind == "bool_eq_left":
        els = split_sexpr_elements(th)
        if not els or len(els) != 3 or els[0] != "=" or len(child_seqs) != 2:
            return False
        if looks_non_bool_term(els[1]) or looks_non_bool_term(els[2]):
            return False
        return (
            child_seqs[0] == (h_drop + [els[1], els[2]], concl)
            and child_seqs[1] == (h_drop + [f"(not {els[1]})", f"(not {els[2]})"], concl)
        )
    if rkind == "bool_ne_left":
        if len(child_seqs) != 2:
            return False
        inner = unwrap_unary(th, "(not ")
        if inner is not None:
            els = split_sexpr_elements(inner)
            if not els or len(els) != 3 or els[0] != "=":
                return False
        else:
            els = split_sexpr_elements(th)
            if not els or len(els) != 3 or els[0] != "!=":
                return False
        if looks_non_bool_term(els[1]) or looks_non_bool_term(els[2]):
            return False
        return (
            child_seqs[0] == (h_drop + [els[1], f"(not {els[2]})"], concl)
            and child_seqs[1] == (h_drop + [f"(not {els[1]})", els[2]], concl)
        )
    if rkind == "ctor_inj_left":
        els = split_sexpr_elements(th)
        if not els or len(els) != 3 or els[0] != "=" or len(child_seqs) != 1:
            return False
        la = split_sexpr_elements(els[1])
        lb = split_sexpr_elements(els[2])
        if not la or not lb or len(la) < 2 or len(la) != len(lb) or la[0] != lb[0]:
            return False
        if not verify_ctor_head_arity(la[0], len(la) - 1, datas, data_arities):
            return False
        exp_h = h_drop + [f"(= {la[k]} {lb[k]})" for k in range(1, len(la))]
        return child_seqs[0] == (exp_h, concl)
    return False


def verify_case_split(detail, labels, hyps, concl, child_seqs, datas, data_arities, enums):
    if len(child_seqs) == 0 or len(labels) != len(child_seqs) or len(set(labels)) != len(labels):
        return False, "invalid CaseSplit children/labels"
    lbl_map = {lbl: child_seqs[i] for i, lbl in enumerate(labels)}

    if detail == "lia_ne":
        if set(labels) != {"lt", "gt"}:
            return False, f"non-exhaustive lia_ne CaseSplit {labels}"
        lt_h, lt_c = lbl_map["lt"]
        gt_h, gt_c = lbl_map["gt"]
        if lt_c != concl or gt_c != concl or not lt_h or len(lt_h) != len(gt_h):
            return False, "lia_ne child sequents mismatch"
        if lt_h[:-1] != gt_h[:-1]:
            return False, "lia_ne base hypotheses differ"
        lt_el = split_sexpr_elements(lt_h[-1])
        gt_el = split_sexpr_elements(gt_h[-1])
        if not lt_el or not gt_el or len(lt_el) != 3 or len(gt_el) != 3:
            return False, "lia_ne split atoms malformed"
        if lt_el[0] != "<" or gt_el[0] != ">" or lt_el[1] != gt_el[1] or lt_el[2] != gt_el[2]:
            return False, "lia_ne split atoms not complementary (< A B)/(> A B)"
        a_s, b_s = lt_el[1], lt_el[2]
        base = lt_h[:-1]
        eqs = {f"(= {a_s} {b_s})", f"(= {b_s} {a_s})"}
        nes = {f"(!= {a_s} {b_s})", f"(!= {b_s} {a_s})", f"(not (= {a_s} {b_s}))", f"(not (= {b_s} {a_s}))"}
        if base == hyps:
            if concl in eqs or any(h in nes for h in hyps):
                return True, ""
            return False, "lia_ne split not justified by equality conclusion or disequality hypothesis"
        if len(base) == len(hyps) - 1:
            for i, h in enumerate(hyps):
                if h in nes and hyps[:i] + hyps[i + 1 :] == base:
                    return True, ""
        return False, "lia_ne base hypotheses do not match parent"

    if detail == "lia_bb":
        if set(labels) != {"le", "ge"}:
            return False, f"non-exhaustive lia_bb CaseSplit {labels}"
        le_h, le_c = lbl_map["le"]
        ge_h, ge_c = lbl_map["ge"]
        if le_c != concl or ge_c != concl or len(le_h) != len(hyps) + 1 or len(ge_h) != len(hyps) + 1:
            return False, "lia_bb child sequents mismatch"
        if le_h[:-1] != hyps or ge_h[:-1] != hyps:
            return False, "lia_bb child hypotheses differ from parent"
        le_el = split_sexpr_elements(le_h[-1])
        ge_el = split_sexpr_elements(ge_h[-1])
        if not le_el or not ge_el or len(le_el) != 3 or len(ge_el) != 3:
            return False, "lia_bb bounds malformed"
        if le_el[0] != "<=" or ge_el[0] != ">=" or le_el[1] != ge_el[1]:
            return False, "lia_bb bounds not on same term"
        k0 = parse_i64_strict(le_el[2])
        k1 = parse_i64_strict(ge_el[2])
        if k0 is None or k1 is None or k0 >= INT_LIMIT or k1 != k0 + 1:
            return False, "lia_bb bounds not complementary (<= X k) / (>= X k+1)"
        return True, ""

    if detail == "bool":
        if set(labels) != {"true", "false"}:
            return False, f"non-exhaustive bool CaseSplit {labels}"
        t_h, t_c = lbl_map["true"]
        f_h, f_c = lbl_map["false"]
        if t_c != concl or f_c != concl or len(t_h) != len(hyps) + 1 or len(f_h) != len(hyps) + 1:
            return False, "bool CaseSplit child sequents mismatch"
        cond = t_h[-1]
        if t_h != hyps + [cond] or f_h != hyps + [f"(not {cond})"]:
            return False, "bool CaseSplit children do not add cond and (not cond)"
        return True, ""

    if detail.startswith("bool:var:"):
        if set(labels) != {"true", "false"}:
            return False, f"non-exhaustive bool:var CaseSplit {labels}"
        vname = detail[9:]
        if not is_valid_var_ident(vname):
            return False, f"invalid bool:var identifier '{vname}'"
        exp_t = ([subst_sexpr_var(h, vname, "true") for h in hyps], subst_sexpr_var(concl, vname, "true"))
        exp_f = ([subst_sexpr_var(h, vname, "false") for h in hyps], subst_sexpr_var(concl, vname, "false"))
        if lbl_map["true"] != exp_t or lbl_map["false"] != exp_f:
            return False, "bool:var CaseSplit child sequents do not match substitution"
        return True, ""

    if detail.startswith("bool:ite:"):
        if set(labels) != {"true", "false"}:
            return False, f"non-exhaustive bool:ite CaseSplit {labels}"
        ite_s = detail[9:]
        els = split_sexpr_elements(ite_s)
        if not els or len(els) != 4 or els[0] != "ite":
            return False, f"malformed bool:ite detail '{detail}'"
        cond_s, then_s, else_s = els[1], els[2], els[3]
        exp_t = (
            [subst_sexpr_subexpr(h, ite_s, then_s) for h in hyps] + [cond_s],
            subst_sexpr_subexpr(concl, ite_s, then_s),
        )
        exp_f = (
            [subst_sexpr_subexpr(h, ite_s, else_s) for h in hyps] + [f"(not {cond_s})"],
            subst_sexpr_subexpr(concl, ite_s, else_s),
        )
        if lbl_map["true"] != exp_t or lbl_map["false"] != exp_f:
            return False, "bool:ite CaseSplit child sequents do not match ite reduction"
        return True, ""

    if detail.startswith("enum:"):
        parts = detail[5:].split("|")
        if len(parts) != 3:
            return False, f"malformed enum CaseSplit detail '{detail}'"
        ename, mode, scrut_s = parts
        if mode not in ("var", "expr"):
            return False, f"invalid enum CaseSplit mode '{mode}'"
        if mode == "var" and not is_valid_var_ident(scrut_s):
            return False, f"invalid enum CaseSplit var '{scrut_s}'"
        if mode == "expr" and not is_valid_single_sexpr(scrut_s):
            return False, f"invalid enum CaseSplit expr '{scrut_s}'"
        if ename not in enums or set(labels) != set(enums[ename]):
            return False, f"non-exhaustive enum CaseSplit for {ename}"
        for lbl, cseq in zip(labels, child_seqs):
            elit = f"{ename}::{lbl}"
            if mode == "var":
                exp = ([subst_sexpr_var(h, scrut_s, elit) for h in hyps], subst_sexpr_var(concl, scrut_s, elit))
            else:
                exp = (
                    [subst_sexpr_subexpr(h, scrut_s, elit) for h in hyps] + [f"(= {scrut_s} {elit})"],
                    subst_sexpr_subexpr(concl, scrut_s, elit),
                )
            if cseq != exp:
                return False, f"enum CaseSplit branch '{lbl}' sequent mismatch"
        return True, ""

    if detail.startswith("data:"):
        parts = detail[5:].split("|")
        if len(parts) != 3 + len(child_seqs):
            return False, f"malformed data CaseSplit detail '{detail}'"
        dname, mode, scrut_s = parts[0], parts[1], parts[2]
        ctor_terms = parts[3:]
        if mode not in ("var", "expr"):
            return False, f"invalid data CaseSplit mode '{mode}'"
        if mode == "var" and not is_valid_var_ident(scrut_s):
            return False, f"invalid data CaseSplit var '{scrut_s}'"
        if mode == "expr" and not is_valid_single_sexpr(scrut_s):
            return False, f"invalid data CaseSplit expr '{scrut_s}'"
        if dname not in datas or set(labels) != set(datas[dname]):
            return False, f"non-exhaustive data CaseSplit for {dname}"
        for lbl, term_s, cseq in zip(labels, ctor_terms, child_seqs):
            if not verify_ctor_pattern_term(dname, lbl, term_s, hyps, concl, scrut_s, datas, data_arities):
                return False, f"data CaseSplit branch '{lbl}' has invalid or colliding binders '{term_s}'"
            if mode == "var":
                exp = ([subst_sexpr_var(h, scrut_s, term_s) for h in hyps], subst_sexpr_var(concl, scrut_s, term_s))
            else:
                exp = (
                    [subst_sexpr_subexpr(h, scrut_s, term_s) for h in hyps] + [f"(= {scrut_s} {term_s})"],
                    subst_sexpr_subexpr(concl, scrut_s, term_s),
                )
            if cseq != exp:
                return False, f"data CaseSplit branch '{lbl}' sequent mismatch"
        return True, ""

    return False, f"unrecognized CaseSplit detail '{detail}'"


def verify_induction(detail, labels, hyps, concl, child_seqs, datas, data_arities):
    if not detail.startswith("data:") or len(child_seqs) == 0 or len(labels) != len(child_seqs) or len(set(labels)) != len(labels):
        return False, "malformed Induction node"
    parts = detail[5:].split("|")
    if len(parts) != 2 + len(child_seqs):
        return False, f"malformed Induction detail '{detail}'"
    dname, vname = parts[0], parts[1]
    ctor_terms = parts[2:]
    if not is_valid_var_ident(vname):
        return False, f"invalid Induction variable '{vname}'"
    if dname not in datas or set(labels) != set(datas[dname]):
        return False, f"non-exhaustive Induction for {dname}: got {labels}"
    for lbl, term_s, cseq in zip(labels, ctor_terms, child_seqs):
        if not verify_ctor_pattern_term(dname, lbl, term_s, hyps, concl, vname, datas, data_arities):
            return False, f"Induction branch '{lbl}' has invalid or colliding binders '{term_s}'"
        exp = ([subst_sexpr_var(h, vname, term_s) for h in hyps], subst_sexpr_var(concl, vname, term_s))
        if cseq != exp:
            return False, f"Induction branch '{lbl}' sequent mismatch"
    return True, ""


def verify_theorem(thm, datas, data_arities, enums):
    if not isinstance(thm, dict):
        return False, 0, 0, "theorem entry is not an object"
    tname = thm.get("name")
    requires = thm.get("requires")
    ensures = thm.get("ensures")
    root_goal = thm.get("root_goal")
    nodes_list = thm.get("nodes")
    root_id = thm.get("root")
    if not isinstance(tname, str) or not tname:
        return False, 0, 0, "missing theorem name"
    if not isinstance(requires, list) or not all(isinstance(x, str) and is_valid_single_sexpr(x) for x in requires):
        return False, 0, 0, "missing or invalid theorem requires list"
    if not isinstance(ensures, str) or not is_valid_single_sexpr(ensures):
        return False, 0, 0, "missing or invalid theorem ensures"
    if not isinstance(root_goal, str) or not root_goal:
        return False, 0, 0, "missing theorem root_goal"
    expected_root = ("; ".join(requires) + " |- " + ensures) if requires else ("|- " + ensures)
    if root_goal != expected_root:
        return False, 0, 0, f"root_goal '{root_goal}' does not match requires/ensures '{expected_root}'"

    if not isinstance(nodes_list, list) or not is_int(root_id):
        return False, 0, 0, "malformed theorem nodes or root"
    nodes = {}
    parsed_goals = {}
    for nd in nodes_list:
        if not isinstance(nd, dict) or not is_int(nd.get("id")) or nd["id"] < 0:
            return False, 0, 0, "malformed node entry"
        nid = nd["id"]
        if nid in nodes:
            return False, 0, 0, f"duplicate node id {nid}"
        nodes[nid] = nd
        seq = parse_sequent(nd.get("goal"))
        if seq is None:
            return False, 0, 0, f"node {nid}: malformed sequent '{nd.get('goal')}'"
        parsed_goals[nid] = seq

    if root_id not in nodes:
        return False, 0, 0, f"root id {root_id} out of range"
    if nodes[root_id].get("goal") != expected_root:
        return False, 0, 0, f"root node goal '{nodes[root_id].get('goal')}' does not match expected theorem sequent '{expected_root}'"

    state = {}
    stats = [0, 0]

    def check_node(nid):
        nd = nodes[nid]
        kind = nd.get("kind", "")
        detail = nd.get("detail", "")
        children = nd.get("children", [])
        labels = nd.get("labels", [])
        if not isinstance(detail, str) or not isinstance(children, list) or not isinstance(labels, list):
            return False, f"node {nid}: invalid detail/children/labels"
        if not all(isinstance(lbl, str) for lbl in labels):
            return False, f"node {nid}: non-string label"
        child_seqs = []
        for cid in children:
            if not is_int(cid) or cid not in nodes:
                return False, f"node {nid}: invalid child id {cid}"
            child_seqs.append(parsed_goals[cid])
        hyps, concl = parsed_goals[nid]

        if kind == "OmegaFarkas":
            if len(children) != 0:
                return False, f"node {nid}: OmegaFarkas must be a leaf"
            ok, err = verify_farkas_payload(nd.get("farkas"), hyps, concl)
            if not ok:
                return False, f"node {nid}: {err}"
            stats[1] += 1
        elif kind == "Refl":
            if len(children) != 0 or not is_refl_conclusion(concl):
                return False, f"node {nid}: invalid Refl conclusion '{concl}'"
        elif kind == "Assumption":
            if len(children) != 0 or not hyps_close_parsed(hyps, concl):
                return False, f"node {nid}: Assumption not closed by hypotheses"
        elif kind == "CtorDisjoint":
            if len(children) != 0:
                return False, f"node {nid}: CtorDisjoint must be a leaf"
            ok, err = verify_ctor_disjoint(hyps, detail, datas, data_arities, enums)
            if not ok:
                return False, f"node {nid}: {err}"
        elif kind == "BoolTaut":
            if len(children) == 0:
                if not is_taut_conclusion(concl) and not hyps_close_parsed(hyps, concl):
                    return False, f"node {nid}: BoolTaut leaf not tautological"
            else:
                if not verify_bool_taut_split(detail, hyps, concl, child_seqs, datas, data_arities):
                    return False, f"node {nid}: BoolTaut split '{detail}' does not match child sequents"
        elif kind == "CaseSplit":
            ok, err = verify_case_split(detail, labels, hyps, concl, child_seqs, datas, data_arities, enums)
            if not ok:
                return False, f"node {nid}: {err}"
        elif kind == "Induction":
            ok, err = verify_induction(detail, labels, hyps, concl, child_seqs, datas, data_arities)
            if not ok:
                return False, f"node {nid}: {err}"
        elif kind == "HaveCut":
            if len(children) != 2 or not detail.startswith("have:"):
                return False, f"node {nid}: HaveCut requires 2 children and have:<name>:<prop> detail"
            after = detail[5:]
            if ":" not in after:
                return False, f"node {nid}: malformed HaveCut detail '{detail}'"
            hname, prop_s = after.split(":", 1)
            prop_s = prop_s.strip()
            if not hname or not is_valid_single_sexpr(prop_s):
                return False, f"node {nid}: invalid HaveCut name/prop in '{detail}'"
            if child_seqs[0] != (hyps, prop_s) or child_seqs[1] != (hyps + [prop_s], concl):
                return False, f"node {nid}: HaveCut children do not match cut proposition '{prop_s}'"
        elif kind == "Rewrite":
            if len(children) < 1 or not detail:
                return False, f"node {nid}: Rewrite requires >= 1 child and rule name"
            for ch_hyps, _ in child_seqs:
                if ch_hyps != hyps:
                    return False, f"node {nid}: Rewrite child hypotheses do not match parent"
        elif kind == "SimpStep":
            if len(children) != 1 or not detail:
                return False, f"node {nid}: SimpStep requires 1 child and detail"
            valid_det = detail in ("simp", "rfl_simp", "auto_simp") or (detail.startswith("unfold:") and len(detail) > 7)
            if not valid_det:
                return False, f"node {nid}: unrecognized SimpStep detail '{detail}'"
            if len(child_seqs[0][0]) != len(hyps):
                return False, f"node {nid}: SimpStep child changed hypothesis count"
        else:
            return False, f"node {nid}: unknown certificate kind '{kind}'"

        return True, ""

    pending = [(nid, False) for nid in nodes if nid != root_id]
    pending.append((root_id, False))
    while pending:
        nid, leaving = pending.pop()
        if leaving:
            state[nid] = 2
            stats[0] += 1
            continue
        st = state.get(nid, 0)
        if st == 1:
            return False, stats[0], stats[1], f"cycle detected at node {nid}"
        if st == 2:
            continue
        ok, err = check_node(nid)
        if not ok:
            return False, stats[0], stats[1], err
        state[nid] = 1
        pending.append((nid, True))
        pending.extend((cid, False) for cid in reversed(nodes[nid].get("children", [])))
    return True, stats[0], stats[1], ""


def validate_type_table(table, label):
    if not isinstance(table, dict):
        return False, f"missing or non-dict '{label}' table in certificate JSON"
    for k, v in table.items():
        if not isinstance(k, str) or not k or not isinstance(v, list) or not all(isinstance(x, str) and x for x in v):
            return False, f"malformed entry '{k}' in '{label}' table"
        if len(set(v)) != len(v):
            return False, f"duplicate constructor/variant in '{label}.{k}'"
    return True, ""


def load_cert_json(path):
    def checked_object(pairs):
        obj = dict(pairs)
        if len(obj) != len(pairs):
            raise ValueError("duplicate JSON object key")
        return obj

    def invalid_constant(token):
        raise ValueError(f"invalid JSON number: {token}")

    if path == "-":
        raw = sys.stdin.buffer.read().decode("utf-8")
    else:
        with open(path, "r", encoding="utf-8") as fh:
            raw = fh.read()
    doc = json.loads(raw, object_pairs_hook=checked_object, parse_constant=invalid_constant)
    if "\\u" in raw:
        pending = [doc]
        while pending:
            value = pending.pop()
            if isinstance(value, str):
                value.encode("utf-8")
            elif isinstance(value, dict):
                pending.extend(value)
                pending.extend(value.values())
            elif isinstance(value, list):
                pending.extend(value)
    return doc


def main():
    if len(sys.argv) > 2:
        print("usage: verify_cert.py [cert.json | -]", file=sys.stderr)
        return 2
    try:
        doc = load_cert_json(sys.argv[1] if len(sys.argv) == 2 else "-")
    except (OSError, ValueError, RecursionError) as exc:
        print(f"error: cannot read certificate: {exc}", file=sys.stderr)
        return 1

    if not isinstance(doc, dict):
        print("error: root JSON value must be an object", file=sys.stderr)
        return 1

    spec_name = doc.get("spec")
    if not isinstance(spec_name, str) or not spec_name:
        print("error: missing spec name in certificate JSON", file=sys.stderr)
        return 1

    datas = doc.get("datas")
    ok_d, err_d = validate_type_table(datas, "datas")
    if not ok_d:
        print(f"error: {err_d}", file=sys.stderr)
        return 1

    enums = doc.get("enums")
    ok_e, err_e = validate_type_table(enums, "enums")
    if not ok_e:
        print(f"error: {err_e}", file=sys.stderr)
        return 1

    data_arities = doc.get("data_arities")
    if data_arities is not None:
        if not isinstance(data_arities, dict):
            print("error: data_arities must be a dict", file=sys.stderr)
            return 1
        for dn, ctors in datas.items():
            amap = data_arities.get(dn)
            if not isinstance(amap, dict) or set(amap.keys()) != set(ctors):
                print(f"error: data_arities mismatch for data type '{dn}'", file=sys.stderr)
                return 1
            for cn, ar in amap.items():
                if not is_int(ar) or ar < 0:
                    print(f"error: invalid arity for '{dn}::{cn}'", file=sys.stderr)
                    return 1
    elif len(datas) > 0:
        print("error: missing data_arities for declared data types", file=sys.stderr)
        return 1

    declared = doc.get("declared_theorems")
    if not is_int(declared) or declared < 0:
        print("error: missing or invalid declared_theorems in certificate JSON", file=sys.stderr)
        return 1

    theorems = doc.get("theorems")
    if not isinstance(theorems, list):
        print("error: missing theorems array in certificate JSON", file=sys.stderr)
        return 1

    if len(theorems) != declared:
        print(
            f"error: theorem count mismatch: declared_theorems={declared}, certificates={len(theorems)}",
            file=sys.stderr,
        )
        return 1

    print(f"spec: {spec_name} ({len(theorems)} theorem certificates)")
    all_ok = True
    total_nodes = 0
    total_farkas = 0
    seen_names = set()
    for thm in theorems:
        tname = thm.get("name", "<unnamed>") if isinstance(thm, dict) else "<invalid>"
        if isinstance(tname, str) and tname in seen_names:
            all_ok = False
            print(f"  FAIL  {tname}  (duplicate theorem certificate)")
            continue
        if isinstance(tname, str):
            seen_names.add(tname)
        ok, n_nodes, n_farkas, err = verify_theorem(thm, datas, data_arities, enums)
        total_nodes += n_nodes
        total_farkas += n_farkas
        if ok:
            print(f"  PASS  {tname}  (nodes={n_nodes}, farkas={n_farkas})")
        else:
            all_ok = False
            print(f"  FAIL  {tname}  ({err})")

    status = "ALL CERTIFICATES VERIFIED" if all_ok else "CERTIFICATE VERIFICATION FAILED"
    print(f"summary: {status} (nodes={total_nodes}, farkas={total_farkas})")
    return 0 if all_ok else 1


if __name__ == "__main__":
    sys.exit(main())
