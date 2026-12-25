"""Plain, unpacked check from Appendix A. Run without -O."""
if not __debug__: raise RuntimeError("Enable assertions")

m, A, B = 256, 16040960, 2560000000000
def corr(v):
    return [sum(x*y for x,y in zip(v,v[d:])) for d in range(m+1)]
v = [100000]*m
for j in range(38):
    C = corr(v)
    w = [max(0,(B-min(C[d],C[d+1])+A-1)//A) for d in range(m)]
    if j == 37:
        v = [max(x,y) for x,y in zip(v,w)]
    else:
        v = [(2*x+y)//3 for x,y in zip(v,w)]
C = corr(v)
assert len(v) == m and min(v) >= 0
assert sum(v) == 23964404
assert min(A*v[d]+C[d+e]-B for d in range(m) for e in (0,1)) == 1585624
assert 10000*(A+sum(v))**2 < 24421*m*B
print("PASS 256 cells and all 512 integer inequalities")
