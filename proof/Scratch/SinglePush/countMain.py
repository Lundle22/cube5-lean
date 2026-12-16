"""Independent Burnside audit of the D5 branch. No solver or Lean imports."""
from countGraph import coords, index, lines, fixed
from itertools import permutations, product
from math import comb
from pathlib import Path
from collections import Counter

def stabilizer(defense):
    points=[coords(i)for i in range(125)]
    for digits in permutations(range(5)):
        if digits[0]>digits[4] or any(digits[i]+digits[4-i]!=4 for i in range(5)):
            continue
        for axes in permutations(range(3)):
            for flip in product(range(2),repeat=3):
                transform=tuple(index(4-digits[p[a]] if f else digits[p[a]]
                    for a,f in zip(axes,flip))for p in points)
                if {transform[p]for p in defense}==defense:
                    yield transform

def main():
    defense={0,24,33,91,104}
    board=set(range(125))-defense-{62}
    raw={frozenset(l)for l in lines()}
    live={l-{62} for l in raw if defense.isdisjoint(l)}
    group=set(stabilizer(defense))
    assert len(raw)==109 and len(group)==12
    assert Counter(map(len,live))=={4:9,5:69}
    # Two different live lines with at most one empty cell would require at least six extra X marks.
    assert all(len(a|b)-2>5 for a in live for b in live if a!=b)
    categories=Counter()
    for g in group:
        assert g[62]==62 and {g[p]for p in board}==board
        assert all(tuple(g[j] for j in h)in group for h in group)
        assert {frozenset(g[p]for p in l)for l in raw}==raw
        categories['total']+=fixed(board,g,5)
        for line in live:
            if {g[p]for p in line}!=line:continue
            for holes in [0,1]:
                inside=len(line)-holes
                action='win' if holes==0 else 'forced'
                categories[(action,len(line))]+=fixed(line,g,inside)*fixed(board-line,g,5-inside)
    rawCounts=Counter(total=comb(119,5))
    for line in live:
        for holes in [0,1]:
            inside=len(line)-holes
            action='win' if holes==0 else 'forced'
            rawCounts[(action,len(line))]+=comb(len(line),inside)*comb(119-len(line),5-inside)
    for totals,size in [(rawCounts,1),(categories,len(group))]:
        assert all(v%size==0 for v in totals.values())
        counts={k:v//size for k,v in totals.items()}
        counts['quiet']=2*counts['total']-sum(counts.values())
        print('raw' if size==1 else 'orbits',counts)
    folder=Path(__file__).parent
    path=folder/'quietChain_reps.bin'
    if path.exists():
        data=path.read_bytes()
        assert len(data)==195*16
        covered=set()
        hist=Counter()
        for i in range(0,len(data),16):
            bits=int.from_bytes(data[i:i+16],'little')
            row={p for p in range(125)if bits>>p&1}
            assert row<=board and len(row)==5
            assert all(len(line-row)>=2 for line in live)
            orbit={frozenset(g[p]for p in row)for g in group}
            assert covered.isdisjoint(orbit)
            covered.update(orbit)
            hist[len(orbit)]+=1
        print('tail raw',len(covered),'orbit sizes',dict(hist))
if __name__=='__main__':
    main()
