"""Cross-check every L1 entry and joint D7 bound as rational numbers."""
from fractions import Fraction as Q
import hashlib
from pathlib import Path
import json
import sys
sys.path.insert(0, str(Path.cwd()/"certificates/code/lib"))
import dataio


def certify(tree):
    if not __debug__:
        raise RuntimeError("requires Python assertions")
    claims = json.loads(Path("certificates/claims.json").read_bytes())["claims"]
    bound = claims["data.budget"]
    assert bound["relation"] == "<=" and Q(bound["rational"]) == Q(bound["value"]) == Q(81,128)
    table = tree/"data/l1fin/table_K80.npz"
    x = dataio.load(tree/"data/l1fin/table_K80_v3.npz")
    y = dataio.load(table)
    meta = json.loads((tree/"data/e2run/data_exact.json").read_bytes())
    assert meta["sha256"] == hashlib.sha256(table.read_bytes()).hexdigest()
    assert meta["table"] == "data/l1fin/table_K80.npz"
    assert len(set(x["leaves"])) == len(y["leaves"]) == 12 and x["leaves"] == y["leaves"]
    assert x["claims"].keys() == y["claims"].keys()
    surplus = {}
    for leaf in x["leaves"]:
        name = "fin_" + Path(leaf).name
        items = dataio.load(tree/"data/l1fin/arb80"/name)["stats"]
        balls = {tuple(q["cl"]): Q(q["v"]) for q in items}
        assert len(balls) == len(items)
        for key, b in balls.items():
            w, v = Q(x["claims"][key][leaf]), Q(y["claims"][key][leaf])
            assert v == min(w, b) and v <= b and b >= w
            surplus[key, leaf] = b-v
    assert len(surplus) == sum(map(len, y["claims"].values())) == 2832
    assert len(surplus) == sum(map(len, x["claims"].values()))
    rows = dataio.load(tree/"data/vcert/gamma_joint.npz")["rows"]
    assert len(rows) == len(set(row[0] for row in rows)) == 12
    for name,l,u,w,t1,m1,t2,m2,g,a,ag in rows:
        assert all(isinstance(z, Q) for z in (l,u,w,t1,m1,t2,m2,g,a,ag))
        assert Q(".621922") <= l <= u <= Q(".630288")
        assert g == w+t1*m1+t2*m2 and ag == a+t1*m1+t2*m2
        assert g <= Q(".004416") and ag <= Q(bound["rational"])
    # The truncated diagnostic in gamma_joint.py remains visible.
    return dict(entries=len(surplus), min_surplus=str(min(surplus.values())),
                boxes=len(rows), D7=bound["rational"],
                above_truncated_diagnostic=sum(row[10] > Q(".632812") for row in rows),
                D7_margin=str(Q(81,128)-max(row[10] for row in rows)))
