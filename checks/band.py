#!/usr/bin/env python3
"""Rational check of the common sign theorem and uniform moments in Appendix E.

Only integers and fractions enter comparisons. The monomial coefficients
are written in ascending order. No special functions or numerical arrays
are inputs. Python 3.10+ and the standard library suffice.
"""
from fractions import Fraction as Q
from math import comb, factorial, lcm

R = tuple(map(Q, '1 3 3.12 2.44 16.598 -31.837 27.276 19.53'.split()))
PI_LO, PI_HI = Q('3.14159265358979'), Q('3.14159265358980')


def need(ok, what):
    if not ok:
        raise ValueError(what)


def product(p, q):
    out = [Q(0)] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out


def moment(p, n=0):
    return sum(c / (j+n+1) for j, c in enumerate(p))


def derivative(p):
    return [j*c for j, c in enumerate(p) if j]


def jets(p):
    left, right = [], []
    while p:
        left.append(p[0])
        right.append(sum(p))
        p = derivative(p)
    return left, right


def bernstein(p):
    n = len(p) - 1
    terms = [v / comb(n, j) for j, v in enumerate(p)]
    den = lcm(*(x.denominator for x in terms))
    z = [int(x * den) for x in terms]
    return [sum(comb(i, j) * z[j] for j in range(i+1)) for i in range(n+1)], den


def halve(b):
    n = len(b)-1
    lo, hi = [], []
    for i in range(n+1):
        lo.append(b[0] << (n-i))
        hi.append(b[-1] << (n-i))
        b = [x+y for x, y in zip(b, b[1:])]
    return lo, hi[::-1]


def positive(b, level=0):
    if min(b) > 0:
        return 1, level
    need(level < 12 and b[0] > 0 and b[-1] > 0, 'nonpositive or undecided Bernstein coefficient')
    (n, i), (m, j) = [positive(a, level+1) for a in halve(b)]
    return n+m, max(i, j)


def transform(p, rad, n):
    co = [Q((-1)**j * rad**(2*j), factorial(2*j)) * moment(p, 2*j) for j in range(n+1)]
    err = Q(rad**(2*n+2), factorial(2*n+2)) * moment(p, 2*n+2)
    return co, err


def scaled(p, lo):
    # Bound x^4 times the nonoscillatory and oscillatory terms of the
    # finite integration-by-parts formula, with the factor pi left in.
    l, r = jets(p)
    need(l[1] == 0 and r[:3] == [0]*3, 'endpoint order')
    low = high = l[3]
    for i in range(5, len(l), 2):
        v = (-1)**((i+1)//2) * l[i] / lo**(i-3)
        low += min(v, Q(0))
        high += max(v, Q(0))
    legs = [sum(abs(r[i]) / lo**(i-3) for i in range(3+k, len(r), 2)) for k in (0, 1)]
    return low, high, sum(x*x for x in legs)


def profile_jets(p):
    l, r = jets(p)
    def row(y, j):
        a, b = Q(0), [Q(0), Q(0)]
        for k in range(3, len(p)):
            factor = Q(factorial(k+j), factorial(k)*y**(k-3))
            if k % 2:
                a += abs(l[k])*factor
            b[k%2] += abs(r[k])*factor
        return a, b[0]**2 + b[1]**2
    for j, (a, b) in enumerate(zip(('6.58335','26.54032','133.94396','812.36725'),
                                    ('248.22751','995.99990','4998.68081','30123.49028'))):
        first, second = row(300, j)
        need(first <= Q(a) and second <= Q(b)**2, 'jet ' + str(j))
    for j, b in enumerate(('259.919','1067.172')):
        need(row(100, j)[1] < Q(b)**2, 'jets from 100')
    for radius, cap in ((100,'85.095992'), (400,'80.890367'), (800,'80.679674')):
        first, second = row(radius, 0)
        x = Q(cap)*PI_LO - first
        need(x > 0 and second < x*x, 'decay at ' + str(radius))
    need(2*l[3]-row(300,0)[0] >= Q('6.37665') and
         2*l[3]-row(100,0)[0] >= Q('5.5420'), 'nonoscillatory lower bound')
    print('PROFILE endpoint values and derivative bounds OK')


def absolute_moments(p, depth):
    # Taylor in u=x/100. On u=(i+w)/2^level the polynomial is in w.
    co, err = transform(p, 100, 150)
    even = [Q(0)]*301
    even[::2] = co
    initial, base = bernstein(even)
    n = len(initial)-1
    totals = [Q(0)]*5
    leaves = 0

    def add(b, i, level):
        nonlocal leaves
        if level < depth and min(b) < 0 < max(b):
            low, high = halve(b)
            add(low, 2*i, level+1)
            add(high, 2*i+1, level+1)
            return
        leaves += 1
        # Integrate w^r times the Bernstein basis against |coefficients|.
        num, den, pieces = list(map(abs, b)), n+1, []
        for r in range(5):
            pieces.append(Q(sum(num), den))
            if r < 4:
                num = [v*(k+r+1) for k,v in enumerate(num)]
                den *= n+r+2
        for j in range(5):
            scaled = sum(comb(j,r)*i**(j-r)*pieces[r] for r in range(j+1))
            totals[j] += scaled/(base << ((n+j+1)*level))
    add(initial, 0, 0)
    caps = list(map(Q, ('1.05625435', '2.41301492', '13.5988483', '230.513169', '8724.14893')))
    for j, cap in enumerate(caps):
        upper = 2*100**(j+1)*(totals[j] + err/(j+1))/PI_LO
        print('moment', j, 'upper in millionths', -(-upper*10**6//1))
        need(upper < cap, 'moment ' + str(j))
    print('PROFILE MOMENTS PASS degree', n, 'depth', depth, 'leaves', leaves)


def compact_band(p, radius=179, top=80, n=132):
    """Simultaneous signs by Taylor in (v/top)^2, including both endpoints."""
    c = [Q(1), -Q(top*top, radius*radius)]
    profile, error = [], Q(35*462, radius**6)*PI_HI
    for j, factor in enumerate((Q(1), Q('6.1')/radius**2, Q(16, radius**4))):
        f, e = transform(product(p,p), top, n)
        error += e*factor
        need(e < Q(1,10**26), 'Taylor error order '+str(j))
        for _ in range(3-j):
            f = product(f,c)
        profile.append([u*factor for u in f])
        p = derivative(p)
    need(moment(product(p,p)) < 462*PI_LO, 'third Plancherel norm')
    for s1, s2 in ((1,1),(1,-1),(-1,1),(-1,-1)):
        f = profile[0].copy()
        for sign, g in ((s1,profile[1]),(s2,profile[2])):
            for i, z in enumerate(g):
                f[i] += sign*z
        f[0] -= error
        b, _ = bernstein(f)
        # Intervals [1/2,1], [1/4,1/2], ..., [1/32,1/16], [0,1/32].
        for k in range(5):
            b, right = halve(b)
            need(min(right)>0, 'compact interval '+str(k))
        need(min(b)>0, 'compact interval at zero')
    print('KERNEL COMPACT PASS 4 signs x 6 intervals, degree', n+3)


def jet_band(p):
    # For v>=80 bound v^2 |C_j| using the endpoint expansion of (q^(j))^2.
    lo, _, sq = scaled(product(p,p),80)
    need(lo > 8 and sq < (lo-8)**2, 'positive uncut convolution')
    for cap in (Q('.45'), Q(883)):
        p = derivative(p)
        l, r = jets(product(p,p))
        need(r[0] == 0, 'boundary term')
        fixed = sum(abs(l[j]) / 80**(j-1) for j in range(1,len(l),2))
        branches = [sum(abs(r[j])/80**(j-1) for j in range(1+i,len(r),2)) for i in range(2)]
        lim = cap*PI_LO - fixed
        need(lim>0 and sum(x*x for x in branches)<lim**2, 'tail coefficient')
    print('KERNEL JETS PASS v^4 pi C0 > 8, v^2 |C1| < .45, v^2 |C2| < 883')


def tilted_band():
    # c=1-4t^2. The normalized tilt has value 1 at s=0.
    a, d = Q('.11'), Q('.1768')
    need(Q('1.3') - (1+exp_upper(2*a))/2 > d, 'normalizing denominator')
    need(1/(1-a*a/2) < Q('1.01') and 1/(1-2*a*a) < Q('1.03'), 'cosh bounds')
    for j, cap in enumerate((Q('.04'), Q('.001'), Q('.001')), start=1):
        need(Q('1.12')*Q('1.01')*a**(2*j) < d*factorial(2*j)*cap, 'tilt derivative')
    need(Q('1.12')*Q('1.03')*2*a*a < d/4, 'second component tilt')
    y = Q(5,4)
    coefficients = [1,6*y,3+12*y*y,8*y**3+12*y]
    need(sum(z*w for z,w in zip(coefficients,map(Q,('.001','.001','.04','1.04')))) < 35,
         'third-order remainder')
    need(6+Q('.04') < Q('6.1') and 15+6*Q('.04')+Q('.001') < 16,
         'linear and quadratic coefficients')
    radius, sr = 179, Q('13.37')
    need(sr**2 < radius and 1-Q(3*17,radius**2)>Q('.998'), 'window mass')
    need(Q('.998')**2 > Q('.98') and Q(7,4)**2 < Q(25,8), 'mixture scale')
    factor = Q('.98') * Q(3,4) * Q(7,4)
    # Multiply by R^(3/2) v^2 on 80<=v<=R.
    cost = Q('6.1')*Q('.45')/sr+(16*883+35*462)/(radius**2*sr)
    main = factor*2/Q('3.15')*(1-Q(1,80)-Q(1,2))
    need(cost < Q('.28') < Q('.39') < main, 'positive middle band')
    # Multiply by R^6 on R<=v<=2R. Split at t=69/100.
    t = Q('.69')
    cost = Q('1.04')*462*Q(3,2)**6
    main = factor*radius**2*sr*2/Q('3.15')*(1-Q(1,radius)-2*t*t)/(2*t)**2
    need(cost < 5500 < 7500 < main, 'positive inner edge')
    cost = Q('1.04')*462*((1-t*t)/t)**6
    main = (factor*radius*sr*16/Q('3.15')**2/(2*t)**3 *
            (Q(1,4)-Q(9,4)/(radius*t))*(1-Q(9,16)*t*t)**4)
    need(cost < 93 < 120 < main, 'positive outer edge')
    print('KERNEL POSITIVITY PASS every Delta>=358, 0<=lambda*Delta<=.22, eta*R^(3/2)>=7/4')


def pi_bound():
    def atan(y):
        return sum(Q((-1)**k, (2*k+1)*y**(2*k+1)) for k in range(13))
    # Machin's identity, alternating series on both terms.
    upper = 16*atan(5) - 4*atan(239) + Q(4, 27*239**27)
    lower = 16*atan(5) - 4*atan(239) - Q(16, 27*5**27)
    need(PI_LO < lower and upper < PI_HI, 'Machin enclosure')


def exp_upper(x):
    need(0 <= x <= 1, 'exponential argument')
    return sum(x**j/factorial(j) for j in range(13)) + 2*x**13/factorial(13)


def log_bound(x, upper=True):
    def part(z):
        u = (z-1)/(z+1)
        need(0 <= u <= Q(1,3), 'logarithm argument')
        s = 2*sum(u**(2*j+1)/(2*j+1) for j in range(22))
        return s + (2*u**45/(45*(1-u*u)) if upper else 0)
    x = Q(x)
    n = 0
    while x > 2:
        x /= 2
        n += 1
    return n*part(Q(2))+part(x)


def root(x, n):
    l, h = Q(0), Q(max(x,1))
    for _ in range(80):
        m = (l+h)/2
        if m**n < x:
            l = m
        else:
            h = m
    need(l**n <= x <= h**n, 'root')
    return l, h


def constants():
    pi_bound()
    c = Q('.11')
    need(exp_upper(c/5) < Q('1.03') and exp_upper(c) < Q('1.12') and
         exp_upper(2*c) < Q('1.2464'), 'exponential constants')
    cosh = sum(c**(2*j)/factorial(2*j) for j in range(1,6))+2*c**12/factorial(12)
    need(cosh < Q('.5005044')*c*c, 'hyperbolic cosine')
    # W, W', W'', W''' on the unit interval. Critical values via u=x^2.
    need(36*Q(1,5)*Q(4,5)**4 < 4 and abs(-6+36*Q(3,5)-30*Q(3,5)**2) < 6
         and (72-120*Q(1,5))**2*Q(1,5) < 48**2, 'cutoff derivatives')
    print('ELEMENTARY PASS pi, exp, cosh and cutoff derivatives')


def moments():
    D, pi, theta, w = 20000, PI_LO, Q('.95'), Q('.055')/20000
    E, b0, b1 = Q('85.095992'), Q('259.919'), Q('1067.172')
    caps = list(map(Q, ('1.05625435', '2.41301492', '13.5988483', '230.513169', '8724.14893')))
    C = list(map(Q, ('1.0563111', '2.4215246', '15.3007682')))
    for j in range(3):
        need(caps[j]+2*E/((3-j)*100**(3-j)) <= C[j], 'full moment '+str(j))
    eps = 12*C[2]/D**2+16*E/(3*D**3)
    need(eps <= Q('4.5908e-7') and eps*D**2 < 12*17, 'normalization')
    z, z2 = 1-eps, 1-12/(pi*D)
    lo, hi = root(D,2)
    eta, elo = 5/(D*lo), 5/(D*hi)
    osc = 2/(pi*D**2)*(16*b0+2*b1+12*(4*b0+b1)*log_bound(Q(D,200)))
    need(Q('5.76')-12*caps[4]/D**2-2*E/100 > 4, 'second lower bound')
    p21 = 2/z*(Q('5.76')+12*caps[4]/D**2+osc)
    p22 = 2/(pi*z2)*(Q(16*D,15)+Q(40,D**2))
    need(p21 < Q('11.520920') and eta*p22 < Q('.0240131') and
         (1-elo)*p21+eta*p22 < Q('11.544913'), 'second moments')
    need(5*Q(16,15)/PI_HI > Q('1.69'), 'second moment derivative')
    m41 = (caps[4]+E*(D-200))/z
    m42 = (Q(16*D**3,105)+Q('47.2'))/(pi*z2)
    fourth = 2*m41+6*(p21/2)**2+eta*(2*m42+6*(p22/2)**2)
    need(fourth < 4760200 and 4760200*w*w/theta < Q('3.79e-5'), 'fourth moment')
    need(eta*p22*w*w/Q('.0602')**2 < Q('5.02e-11'), 'tail')
    # Even Taylor sum through degree 16 bounds cos(sqrt(theta)) above.
    cos2 = sum((-theta)**j/factorial(2*j) for j in range(9))**2
    s = root(theta, 2)[1]
    t04 = Q(278*35,32)
    t0 = root(t04,4)[0]
    t1l, t1h = root(Q('37.5'),3)
    p = Q('41.1271')*(Q(8,35)*t04+278*log_bound(D/t0))+278*Q('0.51280538')
    u = 8*exp_upper(Q('.055'))*p/(2*pi*z*D**3)
    i0 = Q(8,15)*t1h**2+40/t1l
    v = (exp_upper(Q('.11'))/(2*pi*z2))**2 * max(
        s*t1h*(i0+Q(10,D))**2/D**3, s*(1600/t1l+Q(900,D))/D**3, 2500*cos2/D**4)
    l1, l2 = Q('8.893e-17'), Q('4.138e-12')
    need(u*u*cos2 < l1 and v < l2, 'leakage components')
    need(Q('.6303')*Q('.8833')*(l1+eta*l2) < Q('7.46e-6')*theta*w*w, 'leakage')
    # Integrate the cosine series up to 20, use two integrations by parts beyond.
    B = sum(Q((-1)**(j+1)*20**(2*j), 2*j*factorial(2*j)) for j in range(1,62))
    B += sum(Q((-1)**j*20**(2*j), factorial(2*j+1)) for j in range(61))
    need(B-log_bound(20,False)+Q(2,20**2) < Q('.583444'), 'logarithmic constant')
    # The same result with the smaller lower cutoff of Appendix H.
    c, step = 358, Q('.055')/358
    n1, n2 = Q('.99856'), Q('.99464')
    need(1-12*C[2]/c**2 >= n1 and 1-(6*c+8)/(pi*c**2) >= n2, 'H normalizers')
    for j,b in enumerate(('1.058','3.73e-4','3.62e-7')):
        need(C[j]*step**j/n1 < Q(b),'H first component '+str(j))
    need(16**2 < 27*Q('3.1')**2 and
         step*2/(pi*n2)*(log_bound(c)+Q('.584')+Q(1,c)) < Q('6.36e-4') and
         step**2*2/(pi*n2)*(Q(8,15)*c+Q('3.1')/c) < Q('2.89e-6'),'H Fejer')
    print('GAP MOMENTS PASS six bounds for all real c >= 358')
    need(C[0]/z < Q('1.0563116') and w*C[1]/z < Q('6.7e-6') and
         w*w*C[2]/z < Q('1.2e-10'), 'first component norms')
    need(w*2/(pi*z2)*(log_bound(D)+Q('.59')+Q(1,D)) < Q('1.84e-5') and
         w*w*p22/2 < Q('5.14e-8'), 'second component norms')
    print('UNIFORM MOMENTS PASS second, fourth, tail, leakage, absolute norms')


def controls():
    p = product(R, (1,-3,3,-1))
    p[1] += Q(1,10**70)
    for reason, callback in (
        ('endpoint order', lambda: scaled(p,100)),
        ('nonpositive or undecided Bernstein coefficient', lambda: positive([1,0])),
        ('nonpositive or undecided Bernstein coefficient', lambda: positive([1,-3,1])),
        ('logarithm argument', lambda: log_bound(Q(9,10))),
    ):
        try:
            callback()
        except ValueError as exc:
            need(str(exc) == reason, 'unexpected rejection')
        else:
            raise RuntimeError('mutation accepted: '+reason)
    print('BAND CONTROLS PASS 4 rejections')


def certify():
    constants()
    rb, den = bernstein(R)
    need(min(rb) == den and max(rb) == Q('41.127')*den, 'positive spectral profile')
    p = product(R, (1, -3, 3, -1))
    need(moment(p) == Q(2842993, 5544000) and moment(p) < Q('.51280538') and
         moment(p) < PI_LO*Q('.16323103'), 'supremum')
    compact_band(p)
    jet_band(p)
    tilted_band()
    profile_jets(p)
    absolute_moments(p, 6)
    moments()
    controls()


if __name__ == '__main__':
    certify()
