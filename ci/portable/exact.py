"""Additional, exact checks of the refined witness. These do not replace the original checks."""
from fractions import Fraction as Q
import json
from pathlib import Path
import sys
import re


def require(ok, message):
    if not ok:
        raise ValueError(message)


def read(path):
    return json.loads(path.read_bytes())


def integral(x):
    a, b = Q(x["a"]), Q(x["b"])
    edges = [Q(int(p), int(q)) for p, q in x["breaks"]]
    require(len(edges) == 14 and edges[0] == b and edges[-1] == 1 and 1-b in edges
            and all(l < r for l, r in zip(edges, edges[1:])), "partition")
    require(x["n"] == 28 and all(len(x[k]) == 13 and all(len(p) == 28 for p in x[k])
            for k in ("w", "h", "p")), "degree or number of pieces")
    inner, mass = Q(0), a
    for u, v, hh, ww in zip(edges, edges[1:], x["h"], x["w"]):
        # data.py defines the last part to be exactly constant.
        h = [1/a] if u >= 1-b else list(map(Q, hh))
        w = list(map(Q, ww))
        inner += (v-u)*sum(t*z/(i+j+1) for i,t in enumerate(h)
                           for j,z in enumerate(w) if (i+j)%2 == 0)
        mass += (v-u)*sum(t/(i+1) for i,t in enumerate(h) if i%2 == 0)
    return abs(1-inner), mass


def ball(text):
    m = re.fullmatch(r"\[([\d.]+) \+/- ([\d.e+-]+)\]", text)
    require(m is not None, "ball format")
    c, r = map(Q, m.groups())
    require(r >= 0, "negative radius")
    return c-r, c+r


def rounding(interval, printed):
    left, right = interval
    x = Q(printed)
    half = Q(1, 2 * 10**len(printed.split(".")[1]))
    require(x-half < left <= right < x+half, "outside the open rounding cell")
    return min(left-x+half, x+half-right)


def verify(tree, cert):
    claims = read(cert / "claims.json")
    c = claims["constants"]["m_star"]
    x = Q(c["value"])
    require(x == Q(c["rational"]), "printed mass")
    ref = tree / "data/refaudit"
    eps5, mass = integral(read(ref / "approx.json"))
    criterion = read(ref / "criterion.json")
    upper = Q(criterion["data_upper"]["eps5"])
    def limit(name, relation):
        obj = claims["claims"]["reference." + name]
        require(obj["relation"] == relation and Q(obj["rational"]) == Q(obj["value"]), name)
        return Q(obj["rational"])
    require(eps5 <= upper <= limit("data-eps5","<=") == Q("3.2696e-46"), "eps5")
    require(abs(mass-Q("1.56101782110329920343813586785035540358191931"))
            <= limit("mass-approximation","<=") == Q("2e-45"), "mass approximation")
    tab = read(ref / "table.json")["table"]["m*"]
    published = read(cert / "data/refaudit/table.json")["table"]["m*"]
    lo, hi = ball(tab["mid"])
    old_lo, old_hi = ball(published["mid"])
    require(old_lo <= x <= old_hi, "historical table containment")
    require(old_lo < lo <= Q(tab["lo"]) <= Q(tab["hi"]) <= hi < old_hi, "nested enclosures")
    distance = max(abs(lo-x), abs(hi-x))
    require(distance < limit("digits","<") == Q("3.2e-43"), "printed error bound")
    slack = rounding((lo, hi), c["value"])
    return dict(printed=c["value"], old=published["mid"], refined=tab["mid"],
                literal_containment=(lo <= x <= hi), max_error=str(distance),
                rounding_margin=str(slack), eps5_exact=str(eps5), mass_exact=str(mass))


if __name__ == "__main__":
    result = verify(Path(sys.argv[1]), Path(sys.argv[2]))
    Path(sys.argv[3]).write_text(json.dumps(result, indent=2)+"\n")
    for k in ("printed","old","refined","literal_containment","max_error","rounding_margin"):
        print(k, result[k])
    print("Exact integrated residual and rounding checks passed.")
