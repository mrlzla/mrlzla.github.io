"""Finite consistency checks for the paper. Python 3.9+, standard library only.
Copyright 2026 Uladzislau Artsemyeu. Apache-2.0.

Compile the two layers on a four-vertex cycle, routing each vertex via two
sites. Check the actual triples, including the two cyclic port partitions.
The small graph tests the compiler, not the asymptotic graph hypothesis.
"""
from collections import Counter, defaultdict
from itertools import product
from fractions import Fraction


def require(ok):
    if not ok:
        raise ValueError("check failed")


def bit(x, j):
    return (x >> j) & 1


def carries(r, target, switch, values, signs):
    flow = sum(s * x for s, x in zip(signs, values)) - switch + target
    if flow % r:
        return None
    m = flow // r
    require(abs(m) <= 4)
    c = [0]
    for j in range(r.bit_length()):
        a = (sum(s*bit(x, j) for s, x in zip(signs, values))
             - switch*(j == 0) + bit(target, j) - m*bit(r, j))
        require(abs(a) <= 9 and (a+c[-1]) % 2 == 0)
        c.append((a+c[-1])//2)
        require(abs(c[-1]) <= 9)
    require(c[-1] == 0)
    return m, c


def stars():
    total = 0
    for r in (2, 3, 5, 7, 9, 11, 15, 17, 31, 33):
        for signs in [(1, 1, -1), (1, -1, -1)]:
            for t, s in [(0, 0), (0, 1), (r-1, 0), (1, 0), (r-1, 1)]:
                count = sum(carries(r, t, s, x, signs) is not None
                            for x in product(range(r), repeat=3))
                require(count == r*r)
                total += count
    print("legal stars checked", total)


class System:
    def __init__(self):
        self.rows = []
        self.bits = []
        self.owners = []
        self.zeros = {}
        self.complements = {}

    def new(self, v, value):
        require(value in (0, 1))
        self.owners.append(v)
        self.bits.append(int(value))
        return len(self.bits)-1

    def row(self, a, b, c):
        require(len({a,b,c}) == 3)
        self.rows.append((a,b,c))

    def zero(self, v):
        if v not in self.zeros:
            a,b,z,t,e = [self.new(v,i) for i in [1,0,0,0,1]]
            self.row(a,b,z)
            self.row(a,b,t)
            self.row(z,t,e)
            self.zeros[v] = z,t
        return self.zeros[v]

    def neg(self, b):
        v = self.owners[b]
        if b not in self.complements:
            self.complements[b] = self.new(v, 1-self.bits[b])
            self.row(b, self.complements[b], self.zero(v)[0])
        return self.complements[b]

    def copy(self, v, b):
        c = self.new(v, self.bits[b])
        self.row(c, self.neg(b), self.zero(v)[0])
        return c

    def total(self, v, xs, target=None):
        z,t = self.zero(v)
        if not xs:
            require(target is not None)
            self.row(self.neg(target), z, t)
            return
        p = xs[0]
        for a in xs[1:]:
            value = self.bits[p]+self.bits[a]
            y,u = self.new(v,1-value), self.new(v,value)
            self.row(p,a,y)
            self.row(u,y,z)
            p = u
        if target is None:
            self.row(p,z,t)
        else:
            self.row(p,self.neg(target),z)

    def category(self, v, bound, value):
        cat = {i:self.new(v,i == value) for i in range(-bound,bound+1)}
        self.total(v,list(cat.values()))
        return cat

    def site(self,v,r,inputs,signs,switch,target):
        vals = [sum(self.bits[b] << j for j,b in enumerate(x)) for x in inputs]
        s = 0 if switch is None else self.bits[switch]
        out = carries(r,target,s,vals,signs)
        w = r.bit_length()
        m,c = out if out is not None else (0,[0]*(w+1))
        ms = self.category(v,4,m)
        cs = [{0:None}] + [self.category(v,9,i) for i in c[1:-1]] + [{0:None}]
        for j in range(w):
            bits = [self.copy(v,x[j]) for x in inputs]
            coeff = list(signs)
            if j == 0 and switch is not None:
                bits.append(switch)
                coeff.append(-1)
            fields = [ms,cs[j],cs[j+1]]
            marg = {b:[] for b in bits}
            for cat in fields:
                marg.update({b:[] for b in cat.values() if b is not None})
            selectors = []
            for bs in product((0,1),repeat=len(bits)):
                a = sum(e*t for e,t in zip(bs,coeff))+bit(target,j)
                for q,left in product(ms,cs[j]):
                    u = a-q*bit(r,j)+left
                    if u % 2 or u//2 not in cs[j+1]:
                        continue
                    keys = [b for b,t in zip(bits,bs) if t]
                    keys.extend(b for b in (ms[q],cs[j][left],cs[j+1][u//2])
                                if b is not None)
                    good = all(self.bits[b]==t for b,t in zip(bits,bs))
                    good &= all(self.bits[b] for b in keys)
                    y = self.new(v,good)
                    selectors.append(y)
                    for b in keys:
                        marg[b].append(y)
            require(selectors and (out is None or sum(self.bits[b] for b in selectors)==1))
            self.total(v,selectors)
            for b,xs in marg.items():
                self.total(v,xs,b)

    def regular(self, bad):
        # Record all column supports in the final, unpreprocessed incidence system.
        supports = []
        ports = defaultdict(list)
        rowcount = 0
        def put(ids, must_hold):
            nonlocal rowcount
            require(len(set(ids))==3)
            for i in ids:
                supports[i].append(rowcount)
            if must_hold:
                require(sum(bits[i] for i in ids)==1)
            rowcount += 1
        bits = []
        def new(value):
            bits.append(value)
            supports.append([])
            return len(bits)-1
        for row in self.rows:
            for _ in range(3):
                ids = []
                for i in row:
                    p = new(self.bits[i])
                    ports[i].append(p)
                    ids.append(p)
                put(ids, all(self.owners[i] not in bad for i in row))
        for i, pp in ports.items():
            n = len(pp)
            require(n%3 == 0)
            for j in range(0,n,3):
                for start in [j,j+1]:
                    p,q,r = [pp[(start+h)%n] for h in range(3)]
                    x,a,b,c,e = [new(t) for t in (1-self.bits[i],0,0,0,1)]
                    for row in [(p,x,a),(q,x,b),(r,x,c),(a,b,e),(a,c,e),(b,c,e)]:
                        put(row,True)
        require(len(supports) == rowcount == 39*len(self.rows))
        require(all(len(s)==3 for s in supports))
        require(len(set(map(tuple,supports)))==rowcount)
        return rowcount


def example(switches, defect, full):
    h = System()
    n = len(switches)
    k = n//2
    bad = set()
    switches_raw = [h.new(i,s) for i,s in enumerate(switches)]
    for r,t in ((2,k+1),(k+1,k)):
        # Flow on i -> i+1. Shift all imbalance to the chosen defect.
        demand = [s - t*(i==0) for i,s in enumerate(switches)]
        if sum(demand)%r:
            bad.add(defect)
        demand[defect] -= sum(demand)
        def word(i,x):
            return [h.new(i,bit(x%r,j)) for j in range(r.bit_length())]
        edges = [word(i,sum(demand[:i+1])) for i in range(n)]
        for i in range(n):
            # Site 1 sees the old incoming edge. Site 2 sends the outgoing flow.
            inner = word(i,sum(demand[:i])+switches[i]-t*(i==0))
            h.site(i,r,[inner,edges[i-1]],(1,-1),switches_raw[i],(t*(i==0))%r)
            h.site(i,r,[edges[i],inner],(1,-1),None,0)
    require(bad=={defect})
    failures = [row for row in h.rows if sum(h.bits[b] for b in row)!=1]
    require(failures and all(any(h.owners[b] in bad for b in row) for row in failures))
    if full:
        print("cycle base rows",len(h.rows),"regular triples",h.regular(bad))
    return len(h.rows)


def main():
    stars()
    sizes = Counter(example(s,i,i==0 and s in [(1,1,0,0),(1,1,1,0)])
                    for s in product((0,1),repeat=4) for i in range(4))
    require(len(sizes)==1)
    print("switch and defect configurations",sum(sizes.values()))
    for d in range(3,10001):
        k=48*d
        q=k+1
        require(0 < Fraction(q-k,2*q) <= Fraction(k+q,2*q) < 1)
        require(q*(k+1)+(1-q)*k==k+q and 2*((q-1)//2)==q-1)
    print("rounding checked for 3 <= d <= 10000")


if __name__ == "__main__":
    main()
