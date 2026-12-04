"""Materialize the synchronized lane board; produce row witnesses for direct occurrence checks."""
from bisect import bisect_left


def descending(p):
    tops=[]
    for x in p:
        j=bisect_left(tops,-x)
        if j==len(tops): tops.append(-x)
        else: tops[j]=-x
    return len(tops)


def height_board(tau,drawing):
    k=len(tau)
    reflect=descending(tau)<4
    pat=tuple(k-1-x for x in tau) if reflect else tau
    ranks=[]
    for i,x in enumerate(pat):
        ranks.append(max((ranks[j]+1 for j in range(i) if pat[j]>x),default=0))
    height=max(ranks)+1
    assert height>=4
    side=[int(r>=(height+1)//2) for r in ranks]
    m,first,last,events=drawing.schedule()
    m*=3
    first=[3*x for x in first]
    last=[3*x+2 for x in last]
    events={3*j+1:ab for j,ab in events.items()}
    v=len(first)
    lanes=2*k+1
    lengths=[8*(e-b)+7 for b,e in zip(first,last)]
    points=[(a,i,l) for a in range(v) for i in range(lengths[a]) for l in range(lanes)]
    points.extend((v,i,l) for i in range(8*m) for l in range(lanes))
    def key(p,row):
        a,i,l=p
        t=8*first[a]+i if a<v else i
        axis=t+(t%2 if row else 1-t%2)
        pair=events.get(axis//8) if axis%8 in (4,5) else None
        if a==v: off=8*v+5+t%2
        elif t%2 and axis not in (8*first[a],8*last[a]+7): off=8*a+1
        elif pair and pair[1]==a: off=8*pair[0]+3
        else: off=8*a+4
        local=off*lanes+l
        edge=events.get(t//8)
        if (axis%8>=2 and a<v and l<k and edge and edge[side[l]]==a
            and t//8!=last[a] and t%2==0):
            local=(8*v+8)*lanes+(pat[l] if axis%8 in (4,5) else l)
        return axis,local,p
    row,col=[{p:i for i,p in enumerate(sorted(points,key=lambda z:key(z,r)))} for r in (True,False)]
    assert len({key(p,True)[:2] for p in points})==len(points)
    assert len({key(p,False)[:2] for p in points})==len(points)
    n=len(points)
    board=[set() for _ in points]
    base=[0]*n
    for p in points:
        a,i,l=p
        if a==v: moved=p
        else:
            r=max(i-1,0) if i%2==0 else i+1
            c=min(r+1,lengths[a]-1) if r%2==0 else r-1
            moved=(a,c,(l+int(i==0))%lanes)
        base[row[p]]=col[p]
        board[row[p]].update((col[p],col[moved]))
    witnesses=[]
    for j,edge in events.items():
        t=8*j+5
        # For a selected bar, row-axis move rm sends this odd local index to its successor.
        witnesses.append(tuple(row[a,t-8*first[a]+1,l] for l,a in enumerate(edge[s] for s in side)))
    if reflect:
        board=[{n-1-i for i in a} for a in board]
        base=[n-1-i for i in base]
    from classes39 import sign
    swap=int(sign(base)<0)
    below=tau[-1]>tau[0]
    board=[{j+2*below for j in a} for a in board]
    off=0 if below else n
    board.extend(({off+swap},{off+1-swap}))
    return board,witnesses


def tile_board(drawing):
    """Three-lane lift of an unpadded buffered straight board."""
    m,first,last,events=drawing.schedule()
    m*=3
    first=[3*x for x in first]
    last=[3*x+2 for x in last]
    events={3*j+1:ab for j,ab in events.items()}
    v=len(first)
    lengths=[8*(b-a)+7 for a,b in zip(first,last)]
    pts=[(a,i) for a in range(v) for i in range(lengths[a])]+[(v,t) for t in range(8*m)]
    def key(p,r):
        a,i=p
        t=8*first[a]+i if a<v else i
        ax=t+(t%2 if r else 1-t%2)
        uv=events.get(ax//8) if ax%8 in (4,5) else None
        if a==v: o=8*v+5+t%2
        elif t%2 and ax not in (8*first[a],8*last[a]+7): o=8*a+1
        elif uv and a==uv[1]: o=8*uv[0]+3
        else: o=8*a+4
        return ax,o
    rows,cols=[{u:i for i,u in enumerate(sorted(pts,key=lambda u:key(u,r)))} for r in (True,False)]
    out=[set() for _ in range(len(pts)*3)]
    sw=(1,0,2)
    for a,i in pts:
        if a<v:
            r=max(i-1,0) if i%2==0 else i+1
            c=min(r+1,lengths[a]-1) if r%2==0 else r-1
        else: c=i
        for l in range(3):
            z=(l+int(a<v and i==0))%3
            out[3*rows[a,i]+l].update((3*cols[a,i]+sw[l],3*cols[a,c]+sw[z]))
    return out
