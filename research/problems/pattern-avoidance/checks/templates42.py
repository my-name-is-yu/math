"""Generate and verify the local witnesses on the two 15-port axes.

Each key is a permutation of the 15 ports. The selected points use one of
three consecutive cells. All legal rail combinations are checked separately.
"""
from pathlib import Path
from itertools import combinations, product
from classes39 import plan, levels, transform

BASE=Path(__file__).resolve().parent

def certificate(p):
    cfg=plan(p)
    q=cfg.pat
    left=q[:cfg.a]
    right=tuple(i for i in q if i>=len(q)-cfg.b)
    center=[i for i in q[cfg.a:] if i not in right]
    lanes=[[],[]]
    for z,owner in zip(center,levels(center)):
        lanes[owner].append(z)
    names={z:6*o+2*i for o,ls in enumerate(lanes) for i,z in enumerate(sorted(ls))}
    assert all(len(ls)<=3 for ls in lanes)
    extra=[i for i in range(0,12,2) if i not in names.values()]
    axes=[]
    for pins,labels in ((left,sorted(left+tuple(center))),(right,[z for z in q if z not in left])):
        ports={**names,**{z:12+i for i,z in enumerate(pins)}}
        order=[1,3,5]+[ports[z] for z in labels]+extra+[7,9,11]+list(range(12+len(pins),15))
        assert sorted(order)==list(range(15))
        axes.append(tuple(order.index(i) for i in range(15)))
    witness=tuple(left.index(z) if z in left else 9+right.index(z) if z in right else 3+names[z]//2 for z in q)
    for rail in ((0,1),(1,0),(1,1)):
        take=[6*w+2*l+rail[w] for w in (0,1) for l in range(3)]
        assert all(all(ax[i]<ax[j] for i,j in zip(take,take[1:])) for ax in axes)
    def coord(r,p):
        if p<3:
            return (2 if r else 3)*16+axes[0][12+p]
        if p<9:
            return (4 if r else 3)*16+axes[r][2*(p-3)]
        return (4 if r else 5)*16+axes[1][12+p-9]
    assert all(coord(1,i)<coord(1,j) for i,j in zip(witness,witness[1:]))
    assert all((q[i]<q[j])==(coord(0,witness[i])<coord(0,witness[j])) for i,j in product(range(len(q)),repeat=2))
    return q,axes,witness,cfg.op

def generate():
    cps={}
    for line in (BASE/'unreached41.tsv').read_text().splitlines()[1:]:
        _,word=line.split()
        p=tuple(int(c)-1 for c in word)
        # Canonical representative of the entire orbit, independent of the
        # direction selected by the old search.
        rep=min(transform(p,o) for o in range(8))
        if rep not in cps:
            cps[rep]=certificate(rep)
    return cps
if __name__=='__main__':
    certs=generate()
    print('D8 orbits',len(certs),'rank pairs',len(set(tuple(v[1]) for v in certs.values())))

def write_lean():
    def pack(values):
        return sum(z << (4*i) for i,z in enumerate(values))
    records=generate()
    dest=BASE.parent/'lean'/'ClassesWitness42.lean'
    with dest.open('w') as out:
        print('import ClassesTemplate42\nnamespace PermanentMod.Cycle42.Cert\nset_option maxRecDepth 30000\nset_option maxHeartbeats 0',file=out)
        chunks=[]
        for i,(rep,(q,(l,r),w,op)) in enumerate(records.items()):
            if i%5==0: chunks.append([])
            chunks[-1].append(f'⟨{len(q)}, {pack(q)}, {pack(l)}, {pack(r)}, {pack(w)}⟩')
        for i,batch in enumerate(chunks):
            print(f'def batch{i} : List Record := [{", ".join(batch)}]',file=out)
            print(f'private theorem ok{i} : batch{i}.all Record.valid = true := by decide',file=out)
        print('def records : List Record := ['+', '.join(f'batch{i}' for i in range(len(chunks)))+'].flatten',file=out)
        print('theorem checked {c : Record} (h : c ∈ records) : works c.template c.point c.word := by\n  apply Record.sound\n  obtain ⟨l,hl,hc⟩ := List.mem_flatten.mp h\n  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl\n  rcases hl with '+'|'.join(['rfl']*len(chunks)),file=out)
        for i in range(len(chunks)):
            print(f'  · exact List.all_eq_true.mp ok{i} c hc',file=out)
        print('#print axioms checked\nend PermanentMod.Cycle42.Cert',file=out)
if __name__=='__main__':
    import sys
    if '--lean' in sys.argv: write_lean()
