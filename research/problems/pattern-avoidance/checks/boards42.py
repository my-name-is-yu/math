"""Build the two-rank-table boards from bar coordinates, including odd-cycle wire caps.
Enumerate all supported permutations. Detect a forbidden word by inspecting actual
matrix points; enumerate independent sets separately, directly from the edges.
"""
from itertools import product
from pathlib import Path
from classes39 import all_covers, lds, sign, transform
from frames41 import oracle
from templates42 import certificate

FIXTURES = [
    ("P4", [(0,0),(0,1),(1,2),(2,2)], [(0,0,1),(1,1,2),(2,2,3)]),
    ("triangle", [(0,1),(1,1),(0,1)], [(0,0,2),(1,0,1),(1,1,2)]),
    ("edge+isolate", [(1,1)]*3, [(1,0,1)]),
]

def board(bars, edges, axes):
    v, e = len(bars), len(edges)
    coords = sorted({x for span in bars for x in span} | {x for x,_,_ in edges})
    times = {coords.index(x)*(e+1)+i:(u,w) for i,(x,u,w) in enumerate(edges)}
    slots, successor, ranks = [], [], [[],[]]
    def add(keys, nxt):
        slots.append(len(slots))
        successor.append(nxt)
        for side, key in enumerate(keys):
            ranks[side].append(key)
    for w, (left,right) in enumerate(bars):
        first, last = coords.index(left)*(e+1), coords.index(right)*(e+1)+e
        start = 8*first
        half = 4*(last-first+1)
        stop = start+2*half
        base=len(slots)
        for h in range(6*half+1):
            keys=[]
            for b in (0,1):  # row, then column
                if h==6*half:
                    ax,port = stop+b, (0 if b else 6)
                else:
                    leg,u=divmod(h,half)
                    lane,up=divmod(leg,2)
                    ax = start+2*u+b if up else stop-2*u-b
                    port = (2*lane if ax==start else 2*(lane+up) if ax==stop
                            else 0 if ax==stop+1 else 2*lane+up)
                key=16*w+port
                pair=times.get(ax//8)
                if 2<=ax%8<=5 and pair and w in pair:
                    key=16*pair[0]+axes[int(ax%8>=4)][6*pair.index(w)+port]
                keys.append((ax,key))
            add(keys,base+(h+1)%(6*half+1))
    for j in range(len(coords)*(e+1)):
        for side in (0,1):
            t=8*j+2+2*side
            for pin in range(3):
                key=16*times.get(j,(v,v))[0]+axes[side][12+pin]
                add([(t,key),(t+1,key)],len(slots))
    orders=[sorted(slots,key=keys.__getitem__) for keys in ranks]
    assert all(len(set(keys))==len(slots) for keys in ranks)
    rr,cc=[{s:i for i,s in enumerate(order)} for order in orders]
    rows=[set() for _ in slots]
    for i in slots:
        rows[rr[i]].add(cc[i])
        rows[rr[successor[i]]].add(cc[i])
    rowaxes=[ranks[0][i][0] for i in orders[0]]
    colaxes=[ranks[1][i][0] for i in orders[1]]
    return rows,rowaxes,colaxes,times

def replay(tau,bars,edges):
    q,axes,_,op=certificate(tau)
    rows,ra,ca,events=board(bars,edges,axes)
    n=len(rows)
    # Inverse of the target-word symmetry, followed by the two compulsory
    # points chosen by finish (the sign is constant before padding).
    undo_rows=[set() for _ in rows]
    for i,row in enumerate(rows):
        for j in row:
            a,b=i,j
            if op&1: b=n-1-b
            if op&2: a=n-1-a
            if op&4: a,b=b,a
            undo_rows[a].add(b)
    delta=2*int(tau[-1]>=tau[0])
    swap=int(sign(next(all_covers(undo_rows)))<0)
    end=0 if delta else n
    final=[{j+delta for j in row} for row in undo_rows]+[{end+swap},{end+1-swap}]
    good=bad=0
    for p in all_covers(final):
        assert sign(p)==1
        base=transform(tuple(x-delta for x in p[:-2]),op)
        if lds(base)<3:
            good+=1
            continue
        # A local witness suffices to certify presence. Reindex only the
        # values of points actually present; the search knows no wire bits.
        hit=False
        for j in events:
            values=[c for i,c in enumerate(base) if ra[i] in (8*j+2,8*j+4)
                    and ca[c] in (8*j+3,8*j+5)]
            order={v:i for i,v in enumerate(sorted(values))}
            if oracle(tuple(order[c] for c in values))(q):
                hit=True
                break
        assert hit,(tau,edges)
        bad+=1
    expected=sum(all(not(bits[a] and bits[b]) for _,a,b in edges)
                 for bits in product((0,1),repeat=len(bars)))
    assert good==expected and good+bad==2**len(bars)
    return good+bad,len(final)

def main():
    previous={}
    for line in (Path(__file__).parent/'unreached41.tsv').read_text().splitlines()[1:]:
        k,q=line.split()
        previous.setdefault(int(k),[]).append(tuple(int(c)-1 for c in q))
    for k,words in previous.items():
        sample=words if k==6 else [words[i] for i in (0,len(words)//4,len(words)//2,3*len(words)//4,len(words)-1)]
        for name,bars,edges in FIXTURES:
            actual=[replay(tau,bars,edges) for tau in sample]
            print(k,name,'boards',len(actual),'matchings',sum(x[0] for x in actual),
                  'matrix orders',sorted({x[1] for x in actual}),'mismatches 0',flush=True)
if __name__=='__main__':
    main()
