#!/usr/bin/env python3
"""Read the earlier series in blocks of one or two terms.

Uses only the standard library. The three input intervals are mathematical
premises here. The first is unconditional in Lean. The other two require the
analytic identification. See lean/Ruler170/FinitePairs.lean for exact hypotheses.

python3 -IB checks/regroup.py
python3 -IB checks/regroup.py --check checks/candidates/ReadPairs.expected
python3 -IB checks/regroup.py --table
"""
import argparse
from fractions import Fraction as Q
from hashlib import sha256
from pathlib import Path
import sys

MID = Q("1.5610178211032992034381358678503554035819193")
M100 = Q("1.5610178211032992034381358678503554035819193116616322848211588752847767704832974733100177208633419958")
CASES = (
    (5, Q("1.56075"), Q("1.56027794204"), Q("1.5612"), 4, 50),
    (135, MID, MID-Q("3.2e-43"), MID+Q("3.2e-43"), 91, 67991915388261982330580679735393136622117),
    (327, M100+Q("5e-101"), M100, M100+Q("1e-100"), 220,
     426792170075923653698818836641136994848451629711477249541372188724459890573380764271094044097572329),
)


def need(ok, why):
    if not ok:
        raise ValueError(why)


def choose(q, n):
    # Work with integers. divmod implements floor also for a negative input.
    k, r = divmod(q.numerator << n, q.denominator)
    if 3*r <= q.denominator:
        return n, k
    if 3*r >= 2*q.denominator:
        return n, k+1
    return n+1, 2*k+1


def compute(q, depth):
    pairs = [(0, 2)]
    while pairs[-1][0] < depth:
        pair = choose(q, pairs[-1][0]+1)
        if pair[0] > depth:
            break
        pairs.append(pair)
    return pairs


def check(case, rows):
    depth, q, lo, hi, count, last = case
    need(lo < hi and max(q-lo, hi-q) < Q(1,1 << (depth+6)), "input precision")
    need(rows and rows[0] == (0,2), "initial integer")
    total = Q(2)
    for (j,u),(k,v) in zip(rows, rows[1:]):
        need(1 <= k-j <= 2 and k <= depth, "gap")
        # These checks use the entire interval, not an expansion computed at a point.
        err = max(abs(v-(1 << k)*lo), abs(v-(1 << k)*hi))
        need(err < Q(35,96) and err+Q(5,8) < 1, "unique original integer")
        need(err+Q(1,2)+Q(1,1 << 32) < 1, "unique new integer")
        need((k,v) == choose(q, j+1), "choice")
        jump = v-(u << (k-j))
        need(abs(jump) < 1 << (k-j), "digit sum")
        total += Q(jump, 1 << k)
        need(total == Q(v, 1 << k), "telescoping")
    need(len(rows) == count+1 and rows[-1] == (depth,last), "terminal pair")
    return sum(k == j+1 for (j,_),(k,_) in zip(rows,rows[1:]))


def controls(tables):
    q = CASES[-1]
    good = tables[-1]
    bad = list(good)
    j,u = bad[73]
    bad[73] = j,u+1
    for case, rows, reason in [
        (q, [(0,1)]+good[1:], "initial integer"),
        (q, good[:2]+good[3:], "gap"),
        (q, bad, "unique original integer"),
        (q, good[:-1], "terminal pair"),
        ((q[0],q[1],q[2],q[3]+Q('1e-100'),*q[4:]),good,"input precision"),
    ]:
        try:
            check(case, rows)
        except ValueError as exc:
            need(str(exc)==reason, "wrong reason "+str(exc))
        else:
            raise ValueError("accepted change to "+reason)
    for x, pair in [(Q(1,3),(0,0)),(Q(1,2),(1,1)),(Q(2,3),(0,1)),(-Q(1,2),(1,-1))]:
        need(choose(x,0)==pair,"thirds boundary")
    # The 5/8 test by itself does not fix a separate term at the skipped index.
    need(all(abs(k-8*x) <= Q(5,8) for k in (12,13) for x in q[2:4]),
         "ambiguous individual digit")


def inspect(x):
    k = x//1
    rem = 1000*(x-k)
    return k if rem <= 492 else k+1 if rem >= 560 else None


def validate_mask(case, values, pairs):
    limit,q,a,b,*_ = case
    depth = limit-6
    need(len(values) == depth+1, "mask depth")
    need(max(q-a,b-q) < Q(1,1 << (depth+12)), "individual input precision")
    for n,v in enumerate(values):
        x,y = (1 << n)*a, (1 << n)*b
        if v is None:
            need(Q('0.491') < x-x//1 and y-x//1 < Q('0.561'), "missed region")
            continue
        # The two neighbours violate opposite ends of the asymmetric bound.
        need(x-(v-1) >= Q(161,288) and v+1-y >= Q(389,768), "ambiguous numerator")
        need(v-x < Q(389,768) and y-v < Q(161,288), "asymmetric bound")
    for n,v in pairs:
        if n <= depth and values[n] is not None:
            need(v == values[n], "two readings disagree")
    digits = [v-2*u if None not in (u,v) else None for u,v in zip(values,values[1:])]
    need(all(d in (None,-1,0,1) for d in digits), "individual signs")
    need(digits[:7] == [-1,0,0,1,0,0,0], "first seven signs")
    for row, bound in ((values,1),(digits,2)):
        need(all(row[i:i+4].count(None) <= bound for i in range(len(row)-3)), "spacing")
    return digits


def individual(case,pairs):
    limit,q,*_ = case
    depth = limit-6
    values = [inspect((1 << n)*q) for n in range(depth+1)]
    digits = validate_mask(case,values,pairs)
    counts = len(values)-values.count(None), len(digits)-digits.count(None)
    need(counts == {129:(120,109),321:(299,275)}[depth], "individual counts")
    for i,bad,why in [(3,None,'missed region'),(30,((1 << 30)*q)//1,'ambiguous numerator')]:
        copy = list(values)
        copy[i] = bad
        try:
            validate_mask(case,copy,pairs)
        except ValueError as exc:
            need(str(exc)==why,"wrong mask rejection "+str(exc))
        else:
            raise ValueError("accepted mask mutation")
    def symbol(v):
        return "?" if v is None else str(v)
    raw = "".join(f"individual {depth} {n} {symbol(v)} {symbol(d)}\n"
                  for n,(v,d) in enumerate(zip(values,digits+["."])))
    return raw.encode("ascii"),depth,counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--table", action="store_true", help="print depth, block index, position and integer")
    mode.add_argument("--check", type=Path, help="compare with the complete Lean output")
    args = parser.parse_args()
    tables = [compute(c[1],c[0]) for c in CASES]
    singles = [check(c,rows) for c,rows in zip(CASES,tables)]
    controls(tables)
    raw = "".join(f"{case[0]} {i} {n} {k}\n" for case,rows in zip(CASES,tables)
                  for i,(n,k) in enumerate(rows)).encode("ascii")
    masks = [individual(c,rows) for c,rows in zip(CASES[1:],tables[1:])]
    raw += b"".join(m[0] for m in masks)
    for x,v in [("0.492",0),("0.56",1),("0.493",None),("0.559",None)]:
        need(inspect(Q(x)) == v, "asymmetric boundaries")
    if args.table:
        sys.stdout.buffer.write(raw)
        return
    if args.check:
        need(args.check.read_bytes()==raw, "Lean readout")
    for case,s in zip(CASES,singles):
        print(f"u[{case[0]}] = {case[-1]}")
        print(f"{case[-2]} blocks, {s} single, {case[-2]-s} double")
    print("The last two rows and the following readings assume the analytic identification.")
    for _,depth,(u,d) in masks:
        print(f"Through {depth}, {u} of {depth+1} numerators and {d} of {depth} digits")
    print("No compositions enumerated.")
    print("Table SHA256", sha256(raw).hexdigest())
    print("REGROUP PASS 318 states, 452 readings, 9 corruptions rejected, 8 boundary checks")


if __name__ == "__main__":
    main()
