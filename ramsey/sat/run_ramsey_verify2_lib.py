"""Helpers copied from run_ramsey_verify2.py (that script runs on import)."""
from ramsey_sat import *


def burr_roberts(orders):
    t = sum(1 for a in orders if a % 2)
    return sum(a - 2 for a in orders) + (1 if (t % 2 == 0 and t > 0) else 2)


def cat_classes(a, group):
    seen, out = set(), []
    for w, (aa, E) in separated_caterpillars(a).items():
        key = frozenset(patterns(E, a, group))
        if key not in seen:
            seen.add(key)
            out.append((w, (aa, E, 'cat')))
    return out


def ramsey_tl(graphs, group, start, TL):
    """confirm SAT (verified witness) at start-1 and UNSAT at start; None if undecided within TL seconds per solve."""
    n = start
    st1, col = solve_tl(n - 1, graphs, group, TL) if n > 1 else ('SAT', {})
    if st1 != 'SAT':
        return (None if st1 == 'UNKNOWN' else -1), None
    ok = check_colouring(n - 1, col, graphs, group) if n > 1 else True
    st2, _ = solve_tl(n, graphs, group, TL)
    if st2 == 'UNSAT':
        return n, ok
    return (None if st2 == 'UNKNOWN' else -2), ok
