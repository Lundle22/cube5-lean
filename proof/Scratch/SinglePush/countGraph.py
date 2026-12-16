"""Independent, small combinatorial audit of the symmetries used by SPushCut."""
from itertools import permutations,product
from math import comb

def index(coords):
    return sum(a*5**i for i,a in enumerate(coords))
def coords(n):
    return [n//5**k%5 for k in range(3)]
def lines():
    # Digits 0 to 4 stay constant. Digit 5 increases. Digit 6 decreases.
    for kind in product(range(7),repeat=3):
        if max(kind)<5: continue
        yield tuple(sorted(index([(a if a<5 else t if a==5 else 4-t)for a in kind])for t in range(5)))

def maps():
    for axes in permutations(range(3)):
        for flip in [False,True]:
            digit=(4,1,2,3,0)if flip else (0,1,2,3,4)
            yield tuple(index(digit[coords(p)[a]]for a in axes)for p in range(125))

def fixed(points,perm,count):
    remaining=set(points)
    coeff=[1]+[0]*count
    while remaining:
        length=0
        p=next(iter(remaining))
        while p in remaining:
            remaining.remove(p)
            p=perm[p]
            length+=1
        # A fixed subset takes a whole cycle or none of it.
        for i in range(count,length-1,-1):
            coeff[i]+=coeff[i-length]
    return coeff[count]

def main():
    board=set(range(125))-{0,31,62,93,124}
    allLines=set(lines())
    assert len(allLines)==109
    syms=set(maps())
    assert len(syms)==12
    for g in syms:
        assert {g[p]for p in board}==board and g[93]==93
        assert {tuple(sorted(g[p]for p in L))for L in allLines}==allLines
        assert all(tuple(g[q]for q in h)in syms for h in syms)
    wins={tuple(p for p in L if p!=93)for L in allLines if 93 in L and set(L)<=(board|{93})}
    orbits={min(tuple(sorted(g[p]for p in L))for g in syms)for L in wins}
    print('terminal X wins',len(wins),'orbits',len(orbits),sorted(orbits))
    for k in [2,4]:
        total=sum(fixed(board,g,k)for g in syms)
        assert total%len(syms)==0
        print('extra marks',k,'raw',comb(len(board),k),'orbits',total//len(syms))
if __name__=='__main__':main()
