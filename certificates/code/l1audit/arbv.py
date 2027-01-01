# Erdos Problem 170, certificate package.  Piece l1audit: Appendix C (replay in ball arithmetic); verify.py group(s): localization.
# Tags in square brackets such as [core-01] are explained in certificates/INDEX.md; run from the work directory made by verify.py.
"""arbv.py (tag l1audit): THIRD verifier core for lemma L1, in ball arithmetic (python-flint arb, 80 bits).
Written from the mathematics only (statements and proofs: [l1audit-01]); nothing is imported from code/local.

Competitor: positive measure mu on [0,1], rho=mu o mu~ = Leb|[-1,1]+sigma, sigma>=0, |mu|^2<=M ; sb = folded sigma ; c_j = int e^{i xi_j (x-1/2)} dmu ;
|c_j|^2 = N_j = k_j + int cos(xi_j t) dsb ,  k_j = 2 sin(xi_j)/xi_j.
Meaning of the hypotheses (STRONG form, see the note):
  ('low',d,A)  mu([0,d)) >= A       ('up',u,v,B)  mu([u,v]) <= B       ('sup',u,v,B)  sb([u,v]) <= B
  ('lobe',A,dl,hw,c)  lemma 1.5 for the cluster mu|[0,dl]; allowed only if ('low',dl,A) is known.
  ('cone',sd,e,u,v,th)  mu([0,e)) >= th mu([u,v]) (sd=0) or mu((1-e,1]) >= th mu([1-v,1-u]) (sd=1); allowed only if sb([1-e-v,1])<=B is known with th(e+v-u+B/2)<=e.
A box is  arg c_j in [lo_j-PAD, hi_j+PAD] mod 2 pi,  N_j in [Nlo_j,Nhi_j].

bound() returns a ball whose lower end is a lower bound of  int f dmu + int g dsb  over the box:
  weak duality; on every cell [m-r,m+r] the residual R (a trigonometric sum + constant + polynomial there) is bounded below by its second order Taylor
  polynomial at the midpoint m minus sup|R'''| r^3/6 , i.e. NOT by the one-sided end values and h^2/8 sup|R''| used by verify.py/verify2.py.
  Every number is a ball; every float of a certificate is converted exactly."""
from flint import arb, arb_mat, ctx, fmpq
import math
ctx.prec = 80
NC = 8000                                   # cells; every break point is a multiple of 1/4000
R_ = arb(1) / (2 * NC)
PI = arb.pi()
PAD = arb(2) ** (-40)                       # 9.1e-13 : absorbs float pi versus pi
ZERO = arb(0)


def down(x):
    """float <= every point of the ball x"""
    f = float(x.lower()); return math.nextafter(math.nextafter(f, -math.inf), -math.inf)


def up(x):
    f = float(x.upper()); return math.nextafter(math.nextafter(f, math.inf), math.inf)


def setM(M='2.43677664', al=4.49340945790906417530788, m0='1.56027794204', m1='1.5610178219'):
    """constants of the statement; alpha is the exact value of the double (any real number in (0,2 pi) is legitimate in (L))"""
    global AL, ALF, Mb, Smax, K0, eps0, M0, M1, MASS, OMC
    ALF = al; AL = arb(al); Mb = arb(M); Smax = Mb - 2; K0 = 2 - 2 * AL.sin() / AL; eps0 = Mb - K0
    M0 = arb(m0) if isinstance(m0, str) else m0; M1 = arb(m1) if isinstance(m1, str) else m1
    assert M0 * M0 <= K0 and M1 * M1 >= Mb and eps0 > 0
    MASS = Mb.sqrt(); OMC = 1 - AL.cos(); assert AL < 2 * PI and AL > PI


setM()


def ratio(xi):
    """xi>0.  r(xi)=sup_{0<t<=1}(1-cos xi t)/(1-cos al t): (1-cos xi)/(1-cos al) for xi<=al, (xi/al)^2 for every xi>=al (lemma 1.2, extended)"""
    assert xi > 0
    if xi <= AL: return (1 - xi.cos()) / OMC
    assert xi >= AL; return (xi / AL) ** 2


def apriori(xif):
    xi = arb(xif); k = 2 * xi.sin() / xi; r = ratio(xi); ex = (r - 1).max(ZERO)
    return max(down(k + K0 - 2 - ex * eps0), 0.), up(k + Smax)


def idx(q):
    """index on the NC grid of a break point (exact multiple of 1/4000 is meant)"""
    k = round(q * 4000); assert abs(q * 4000 - k) < 1e-9 and 0 <= k <= 4000, q
    return k * (NC // 4000)


def rat(q):
    k = round(q * 4000); assert abs(q * 4000 - k) < 1e-9, q
    return fmpq(k, 4000)


_col = {}


def columns(xf):
    """values at the cell midpoints of cos, sin of xf*(m-1/2) and of xf*m"""
    if xf not in _col:
        x = arb(xf); h = x / 2; c = []; s = []; c0 = []; s0 = []
        for i in range(NC):
            a = x * (2 * i + 1) / (2 * NC); u, v = a.sin_cos(); s0.append(u); c0.append(v); u, v = (a - h).sin_cos(); s.append(u); c.append(v)
        _col[xf] = (c, s, c0, s0)
    return _col[xf]


_lob = {}


def lobcol(hw):
    """cos(w m), sin(w m) at the midpoints, w=pi/(2 hw)"""
    if hw not in _lob:
        w = PI / (2 * arb(hw)); c = []; s = []
        for i in range(NC): u, v = (w * (2 * i + 1) / (2 * NC)).sin_cos(); s.append(u); c.append(v)
        _lob[hw] = (w, c, s)
    return _lob[hw]


class Tab:
    """tables for a list of frequencies (floats, taken as exact numbers)"""
    cache = {}

    def __init__(s, xis):
        s.xf = [float(x) for x in xis]; s.K = len(s.xf); s.xi = [arb(x) for x in s.xf]; s.k = [2 * x.sin() / x for x in s.xi]
        s.ap = [apriori(x) for x in s.xf]; cols = [columns(x) for x in s.xf]; K = s.K; A = []; B = []
        for i in range(NC):
            A += [c[0][i] for c in cols]; A += [c[1][i] for c in cols]; B += [c[2][i] for c in cols]; B += [c[3][i] for c in cols]
        s.A = arb_mat(NC, 2 * K, A); s.B = arb_mat(NC, 2 * K, B)

    @staticmethod
    def get(xis):
        key = tuple(float(x) for x in xis)
        if key not in Tab.cache: Tab.cache[key] = Tab(xis)
        return Tab.cache[key]


_lobe = {}


def lobe(A, dl, hw, c):
    """lemma 1.5:  -Aw int cos(w(y-c)) 1_{|y-c|<hw,y>dl} dmu + (1/2) int W dsb >= -I """
    key = (A, dl, hw, c)
    if key not in _lobe:
        d, h, cc = rat(dl), rat(hw), rat(c); assert d < 2 * h and d + h <= cc and cc <= 1            # w dl < pi ; dl+hw <= c <= 1
        w = PI / (2 * arb(h)); Lz = 2 * (arb(d) - (AL * arb(d)).sin() / AL); v = arb(A) ** 2 - ratio(w) * (eps0 + Lz); assert v > 0
        Aw = v.sqrt(); m = min(h, 1 - cc + d); I = (1 + (w * arb(m)).sin()) / w; _lobe[key] = (hw, w, Aw, I, cc, d, h, (w * arb(cc)).sin_cos(), (w * arb(cc - d)).sin_cos())
    return _lobe[key]


def quadmin(d, e):
    """lower bound of  min_{|s|<=R_} d s + e s^2/2"""
    a = abs(d); t = -a * R_
    if e > 0:
        if a >= e * R_: return t + e * R_ * R_ / 2          # minimum at an end
        return t.max(-d * d / (2 * e))                      # both are lower bounds
    return t + e.min(ZERO) * R_ * R_ / 2


def cellmin(E, segs, lob, poly, D3):
    """min over all cells; E = flat list (value, derivative, second derivative) of the trigonometric part at the midpoints; segs: list (i0,i1,const); lob/poly: per segment"""
    best = None; q3 = R_ ** 3 / 6
    for n, (i0, i1, cst) in enumerate(segs):
        L = lob[n]; p = poly[n]; d3 = D3; V = E[3 * i0:3 * i1:3]; D = E[3 * i0 + 1:3 * i1:3]; S = E[3 * i0 + 2:3 * i1:3]
        for hw, (a, b) in L.items():
            w, cw, sw = lobcol(hw); n2 = a * a + b * b; d3 = d3 + w ** 3 * (n2.sqrt() if n2 > 0 else abs(a) + abs(b)); aw = a * w; bw = b * w; aww = aw * w; bww = bw * w
            for k in range(i1 - i0): c, s = cw[i0 + k], sw[i0 + k]; V[k] = V[k] + a * c + b * s; D[k] = D[k] + bw * c - aw * s; S[k] = S[k] - aww * c - bww * s
        if p:
            c0, c1, c2 = p; e2 = 2 * c2
            for k in range(i1 - i0): m = arb(2 * (i0 + k) + 1) / (2 * NC); V[k] = V[k] + c0 + m * (c1 + m * c2); D[k] = D[k] + c1 + e2 * m; S[k] = S[k] + e2
        thr = V[0]
        for v in V: thr = thr.min(v)
        mn = None; z = d3 * q3; sup2 = ZERO                                       # sup|R''| on the segment <= max |R''(m)| + d3 r
        for s in S: sup2 = sup2.max(abs(s))
        c = (sup2 + d3 * R_) * R_ * R_ / 2
        for v, d, e in zip(V, D, S):
            if v - abs(d) * R_ - c > thr: continue                                # this cell cannot contain the minimum
            t = v + quadmin(d, e); mn = t if mn is None else mn.min(t)
        t = mn + cst - z; best = t if best is None else best.min(t)
    return best


def segments(windows, lobs, polys):
    """windows: (i0,i1,ball) ; lobs: (i0,i1,hw,a,b) ; polys: (i0,i1,c0,c1,c2). -> common segments"""
    ed = {0, NC}
    for w in windows + lobs + polys: ed.add(min(max(w[0], 0), NC)); ed.add(min(max(w[1], 0), NC))
    ed = sorted(ed); segs = []; L = []; P = []
    for i0, i1 in zip(ed[:-1], ed[1:]):
        c = ZERO
        for a, b, v in windows:
            if a <= i0 and i1 <= b: c = c + v
        d = {}
        for a, b, hw, x, y in lobs:
            if a <= i0 and i1 <= b: u, v = d.get(hw, (ZERO, ZERO)); d[hw] = (u + x, v + y)
        p = None
        for a, b, x, y, z in polys:
            if a <= i0 and i1 <= b: p = (x, y, z) if p is None else (p[0] + x, p[1] + y, p[2] + z)
        segs.append((i0, i1, c)); L.append(d); P.append(p)
    return segs, L, P


def bound(T, lo, hi, Nlo, Nhi, corner, iq, mt, obj, detail=None):
    """lower bound (ball) for the functional obj on the box; the caller guarantees that the hypotheses iq are known"""
    K = T.K; P = [ZERO] * K; Q = [ZERO] * K; C = [ZERO] * K; cm = ZERO; cs = ZERO; b = ZERO; Wm = []; Ws = []; Lm = []; Ls = []; Pm = []
    # R_mu = f - sum y_i f_i ,  R_sb = g - sum y_i g_i   are accumulated directly (note the signs)
    def nn(y):
        y = float(y); assert y >= 0 and math.isfinite(y), y; return y
    y = nn(mt['mass1'])
    if y: y = arb(y); cm -= y * (M0 + M1); cs += y; b += y * (2 + M0 * M1)                                # (m-m0)(m1-m)>=0 with m^2=2+S
    y = nn(mt['bud'])
    if y: y = arb(y); cs += y; b -= y * Smax                                                             # S<=M-2
    act = [int(j) for j in mt['act']]; assert len(act) == len(mt['chord']) == len(mt['wp']) == len(mt['wm'])
    for i, j in enumerate(act):
        y, yp, ym = nn(mt['chord'][i]), nn(mt['wp'][i]), nn(mt['wm'][i]); assert 0 <= j < K
        if y == yp == ym == 0: continue
        l, h = arb(float(lo[j])), arb(float(hi[j])); D = (h - l) / 2 + PAD; th = (h + l) / 2; assert D >= 0 and D < PI / 2, (j, D)
        sD, cD = D.sin_cos(); sn, cn = th.sin_cos(); y, yp, ym = arb(y), arb(yp), arb(ym)
        # chord: Re(c e^{-i th}) - cos D (c0+sl N) >= 0 ; wedges: sin D Re(c e^{-i th}) -+ cos D Im(c e^{-i th}) >= 0
        re = y + (yp + ym) * sD; im = (ym - yp) * cD                                                     # coefficients of Re and Im of c e^{-i th}
        P[j] -= re * cn - im * sn; Q[j] -= re * sn + im * cn                                             # Re=(cos th,sin th).(Re c,Im c), Im=(-sin th,cos th).(Re c,Im c)
        if float(mt['chord'][i]) > 0:
            a0, a1 = arb(float(Nlo[j])), arb(float(Nhi[j])); assert a0 >= 0 and a1 >= a0 and a1 > 0; s0, s1 = a0.sqrt(), a1.sqrt(); sl = 1 / (s0 + s1); c0 = s0 * s1 * sl   # secant of sqrt through both ends
            C[j] += y * cD * sl; b += y * cD * (c0 + sl * T.k[j])
    lam, z2, z3 = mt['lam'], mt['z2'], mt['z3']; assert len(lam) == len(z2) == len(z3) == K
    for j in range(K):
        l = nn(lam[j]); u, v = float(z2[j]), float(z3[j]); assert math.isfinite(u) and math.isfinite(v)
        if l == 0: assert u == 0 and v == 0; continue
        l, u, v = arb(l), arb(u), arb(v); C[j] -= l; P[j] -= 2 * u; Q[j] -= 2 * v; b -= l * T.k[j] + (u * u + v * v) / l       # |sqrt(l) c + z/sqrt(l)|^2>=0, |c|^2=N
    l = nn(mt['l5']); z = float(mt['z5'])
    if l: l = arb(l); z = arb(z); cs -= l; cm -= 2 * z; b -= 2 * l + z * z / l                           # (sqrt(l) m+z/sqrt(l))^2>=0
    else: assert z == 0
    assert len(corner) >= len(mt['cu']) == len(mt['cv'])        # old certificates use a prefix of the corner list; any pairing (ep,u,v) with u,v>=0 is a valid inequality
    for ep, u, v in zip(corner, mt['cu'], mt['cv']):
        u, v = nn(u), nn(v); e = rat(ep); assert 0 < e <= 1
        if u: Wm.append((0, idx(ep), -arb(u)))
        if v: Wm.append((NC - idx(ep), NC, -arb(v)))
        if u and v: b += 2 * (arb(u) * arb(v) * arb(e)).sqrt()
    ex = mt['extra']; assert len(ex) == len(iq)
    for q, y in zip(iq, ex):
        y = nn(y)
        if y == 0: continue
        y = arb(y); k = q[0]
        if k == 'low': Wm.append((0, idx(q[1]), -y)); b += y * arb(float(q[2]))
        elif k == 'up': Wm.append((idx(q[1]), idx(q[2]), y)); b -= y * arb(float(q[3])); assert q[1] < q[2]
        elif k == 'sup': Ws.append((idx(q[1]), idx(q[2]), y)); b -= y * arb(float(q[3])); assert q[1] < q[2]
        elif k == 'lobe':
            hw, w, Aw, I, cc, d, h, (s1, c1), (s2, c2) = lobe(*[float(t) for t in q[1:]]); g = lambda r: int(r * NC)
            for r in (cc, d, h): assert (r * NC).q == 1
            Lm.append((g(max(cc - h, d)), g(min(cc + h, fmpq(1))), hw, y * Aw * c1, y * Aw * s1))             # -y*(-Aw cos(w(y-c)))
            Ls.append((g(max(cc - d - h, fmpq(0))), g(cc - d), hw, -y / 2 * c2, -y / 2 * s2)); Ls.append((g(cc), g(min(cc + h, fmpq(1))), hw, -y / 2 * c1, -y / 2 * s1)); Ws.append((g(cc - d), g(cc), -y / 2)); b -= y * I
        elif k == 'cone':                                            # strong form  mu([0,e)) >= th mu([u,v])  (side 0), mirror image (side 1) ; the caller has checked th (Know.ok)
            _, sd, e, u, v, th = q; assert sd in (0, 1) and 0 < e and 0 <= u < v and idx(e) + idx(v) <= NC and th >= 0; t = y * arb(float(th))
            if sd == 0: Wm.append((0, idx(e), -y)); Wm.append((idx(u), idx(v), t))
            else: Wm.append((NC - idx(e), NC, -y)); Wm.append((NC - idx(v), NC - idx(u), t))
        else: raise ValueError(q)
    if obj is None or obj[0] == 'S': cs += 1
    elif obj[0] == 'mu': _, u, v, c = obj; assert u < v; Wm.append((idx(u), idx(v), arb(float(c))))
    elif obj[0] == 'sb': _, u, v, c = obj; assert u < v; Ws.append((idx(u), idx(v), arb(float(c))))
    elif obj[0] == 'steps':
        for u, v, c in obj[1]: assert u < v; Wm.append((idx(u), idx(v), arb(float(c)) * arb(float(obj[2]))))
    elif obj[0] == 'tr': j = T.xf.index(float(obj[1])); P[j] += arb(float(obj[2])); Q[j] += arb(float(obj[3]))
    elif obj[0] == 'N': j = T.xf.index(float(obj[1])); C[j] += arb(float(obj[2]))
    elif obj[0] == 'p2': _, u, v, c0, c1, c2 = obj; assert u < v; Pm.append((idx(u), idx(v), arb(float(c0)), arb(float(c1)), arb(float(c2))))
    else: raise ValueError(obj)
    X = T.xi; D3m = ZERO; D3s = ZERO; X2 = [x * x for x in X]
    for j in range(K): n2 = P[j] * P[j] + Q[j] * Q[j]; D3m += (n2.sqrt() if n2 > 0 else abs(P[j]) + abs(Q[j])) * X2[j] * X[j]; D3s += abs(C[j]) * X2[j] * X[j]
    E = (T.A * arb_mat(2 * K, 3, [t for j in range(K) for t in (P[j], X[j] * Q[j], -X2[j] * P[j])] + [t for j in range(K) for t in (Q[j], -X[j] * P[j], -X2[j] * Q[j])])).entries()
    F = (T.B * arb_mat(2 * K, 3, [t for j in range(K) for t in (C[j], ZERO, -X2[j] * C[j])] + [t for j in range(K) for t in (ZERO, -X[j] * C[j], ZERO)])).entries()
    sg, lb, pl = segments(Wm, Lm, Pm); m1 = cellmin(E, sg, lb, pl, D3m) + cm
    sg, lb, pl = segments(Ws, Ls, []); m2 = cellmin(F, sg, lb, pl, D3s) + cs
    out = b + m1.min(ZERO) * MASS + m2.min(ZERO) * Smax
    if detail is not None: detail.update(m1=m1, m2=m2, b=b, D3m=D3m, D3s=D3s, P=P, Q=Q, C=C, cm=cm, cs=cs, Wm=Wm, Ws=Ws, Lm=Lm, Ls=Ls)
    assert out.is_finite(); return out
