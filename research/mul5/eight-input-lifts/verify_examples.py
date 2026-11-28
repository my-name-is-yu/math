#!/usr/bin/env python3
"""Replay the nonlinear and flat witnesses, field arithmetic and slope solver.
This checks the actual input-output maps and ANF, independently of synthesis.
It does not establish either finite-field lower bound.
"""
import json
from pathlib import Path

from construct import construct
from field_sections import multiply
from verify_lifts import target

HERE = Path(__file__).resolve().parent


def execute(cert, size, flat):
    gates, masks = cert['gates'], cert['outputs']
    assert len(gates)==size and all(len(g)==2 for g in gates)
    for j,g in enumerate(gates):
        assert all(isinstance(m,int) and 0<m<1<<(8+(0 if flat else j)) for m in g)
    assert all(isinstance(m,int) and 0<=m<1<<(8+size) for m in masks)
    wires, values = [], []
    for x in range(256):
        w=x
        for j,(a,b) in enumerate(gates):
            w |= ((w&a).bit_count() & (w&b).bit_count() & 1) << (8+j)
        wires.append(w>>8)
        values.append(sum(((w&m).bit_count() & 1)<<i for i,m in enumerate(masks)))
    return wires, values


def main():
    record=json.loads((HERE/'cancellation.json').read_text())
    wires,vals=execute(record['general'],7,False)
    assert vals==execute(record['flat'],7,True)[1]
    assert vals==[target(record['slope'],x) for x in range(256)]
    for i in range(8):
        for x in range(256):
            if x>>i&1:
                wires[x]^=wires[x^(1<<i)]
    higher=[(mask,wires[mask]) for mask in range(256) if mask.bit_count()>2 and wires[mask]]
    assert len(higher)==18 and all(v==96 and m.bit_count()==3 for m,v in higher)
    assert not any(all(vals[x]^vals[x^d]==vals[d]^vals[0] for x in range(256)) for d in range(1,256))
    full=json.loads((HERE/'field-full.json').read_text())
    assert execute(full,9,True)[1]==[multiply(x&15,x>>4) for x in range(256)]
    for slope in (0,1,1161,173912,991234,2097151):
        cert=construct(slope)
        assert execute(cert,7,True)[1]==[target(slope,x) for x in range(256)]
    print('Nonlinear and flat circuits agree on 256 inputs; 18 shared cubic terms. '
          'Full GF(16) multiplication is correct on all 256 inputs.')


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable Python assertions')
    main()
