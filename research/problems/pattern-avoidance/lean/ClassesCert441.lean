import ClassesRead41
namespace PermanentMod.Frame41.Cert
open Equiv
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
private def p321 : Perm (Fin 3) := mkPerm (![2,1,0]) (![2,1,0]) (by decide) (by decide)

private theorem rp321 : Reached p321 := rename .triple (by decide)

private def p1 : Perm (Fin 1) := mkPerm (![0]) (![0]) (by decide) (by decide)

private def p1234 : Perm (Fin 4) := mkPerm (![0,1,2,3]) (![0,1,2,3]) (by decide) (by decide)

private theorem rp1234 : Reached p1234 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p1⟩ : Frame 1) (Reached.reflect (rp321))) (by decide)

private def p3421 : Perm (Fin 4) := mkPerm (![2,3,1,0]) (![3,2,0,1]) (by decide) (by decide)

private theorem rp3421 : Reached p3421 := .window ⟨![0,2,3],by decide,by decide⟩ ⟨![(1,2),(3,0),(2,1),(2,0)],by decide,by decide⟩

private def p1243 : Perm (Fin 4) := mkPerm (![0,1,3,2]) (![0,1,3,2]) (by decide) (by decide)

private theorem rp1243 : Reached p1243 := rename (Reached.reflect (Reached.transpose (rp3421))) (by decide)

private def p4231 : Perm (Fin 4) := mkPerm (![3,1,2,0]) (![3,1,2,0]) (by decide) (by decide)

private theorem rp4231 : Reached p4231 := .tiles ⟨0,1,3,by decide⟩ ⟨fun _ => false,![((1,2),0),((2,1),0),((2,1),1),((2,0),0)],by decide,by decide⟩

private def p1324 : Perm (Fin 4) := mkPerm (![0,2,1,3]) (![0,2,1,3]) (by decide) (by decide)

private theorem rp1324 : Reached p1324 := rename (Reached.reflect (rp4231)) (by decide)

private def p2431 : Perm (Fin 4) := mkPerm (![1,3,2,0]) (![3,0,2,1]) (by decide) (by decide)

private theorem rp2431 : Reached p2431 := .window ⟨![1,2,3],by decide,by decide⟩ ⟨![(1,1),(1,2),(2,1),(2,0)],by decide,by decide⟩

private def p1342 : Perm (Fin 4) := mkPerm (![0,2,3,1]) (![0,3,1,2]) (by decide) (by decide)

private theorem rp1342 : Reached p1342 := rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2431)))) (by decide)

private def p1423 : Perm (Fin 4) := mkPerm (![0,3,1,2]) (![0,2,3,1]) (by decide) (by decide)

private def p1432 : Perm (Fin 4) := mkPerm (![0,3,2,1]) (![0,3,2,1]) (by decide) (by decide)

private theorem rp1432 : Reached p1432 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (rp321)) (by decide)

private def p2134 : Perm (Fin 4) := mkPerm (![1,0,2,3]) (![1,0,2,3]) (by decide) (by decide)

private def p2143 : Perm (Fin 4) := mkPerm (![1,0,3,2]) (![1,0,3,2]) (by decide) (by decide)

private theorem rp2143 : Reached p2143 := rename .pairs (by decide)

private def p2314 : Perm (Fin 4) := mkPerm (![1,2,0,3]) (![2,0,1,3]) (by decide) (by decide)

private def p2341 : Perm (Fin 4) := mkPerm (![1,2,3,0]) (![3,0,1,2]) (by decide) (by decide)

private def p3142 : Perm (Fin 4) := mkPerm (![2,0,3,1]) (![1,3,0,2]) (by decide) (by decide)

private theorem rp3142 : Reached p3142 := .spiral (η:=p3142) (by unfold Classes39.Spiral.forbidden; decide) ⟨![0,1,2,3],by decide,by decide⟩ ⟨![(3,1),(4,1),(5,1),(4,0)],by decide,by decide⟩

private def p2413 : Perm (Fin 4) := mkPerm (![1,3,0,2]) (![2,0,3,1]) (by decide) (by decide)

private theorem rp2413 : Reached p2413 := rename (Reached.reflect (rp3142)) (by decide)

private def p3124 : Perm (Fin 4) := mkPerm (![2,0,1,3]) (![1,2,0,3]) (by decide) (by decide)

private def p3214 : Perm (Fin 4) := mkPerm (![2,1,0,3]) (![2,1,0,3]) (by decide) (by decide)

private def p3241 : Perm (Fin 4) := mkPerm (![2,1,3,0]) (![3,1,0,2]) (by decide) (by decide)

private def p3412 : Perm (Fin 4) := mkPerm (![2,3,0,1]) (![2,3,0,1]) (by decide) (by decide)

private def p4123 : Perm (Fin 4) := mkPerm (![3,0,1,2]) (![1,2,3,0]) (by decide) (by decide)

private def p4132 : Perm (Fin 4) := mkPerm (![3,0,2,1]) (![1,3,2,0]) (by decide) (by decide)

private def p4213 : Perm (Fin 4) := mkPerm (![3,1,0,2]) (![2,1,3,0]) (by decide) (by decide)

private def p4312 : Perm (Fin 4) := mkPerm (![3,2,0,1]) (![2,3,1,0]) (by decide) (by decide)

private def p4321 : Perm (Fin 4) := mkPerm (![3,2,1,0]) (![3,2,1,0]) (by decide) (by decide)

private def table : List {p : Perm (Fin 4) // Reached p} := [
⟨p1234,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp1234))))) (by decide)⟩,
⟨p1243,rename (Reached.transpose (rp1243)) (by decide)⟩,
⟨p1324,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp1324))))) (by decide)⟩,
⟨p1342,rename (rp1342) (by decide)⟩,
⟨p1423,rename (Reached.transpose (rp1342)) (by decide)⟩,
⟨p1432,rename (Reached.transpose (rp1432)) (by decide)⟩,
⟨p2134,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp1243))))) (by decide)⟩,
⟨p2143,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2143))))) (by decide)⟩,
⟨p2314,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp1342)))) (by decide)⟩,
⟨p2341,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp1432)))) (by decide)⟩,
⟨p2413,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2413))))) (by decide)⟩,
⟨p2431,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp1342)))) (by decide)⟩,
⟨p3124,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp1342))))) (by decide)⟩,
⟨p3142,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2413)))) (by decide)⟩,
⟨p3214,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp1432))))) (by decide)⟩,
⟨p3241,rename (Reached.transpose (Reached.reflect (rp1342))) (by decide)⟩,
⟨p3412,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2143)))) (by decide)⟩,
⟨p3421,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp1243)))) (by decide)⟩,
⟨p4123,rename (Reached.reflect (Reached.transpose (rp1432))) (by decide)⟩,
⟨p4132,rename (Reached.reflect (Reached.transpose (rp1342))) (by decide)⟩,
⟨p4213,rename (Reached.reflect (rp1342)) (by decide)⟩,
⟨p4231,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp1324)))) (by decide)⟩,
⟨p4312,rename (Reached.reflect (Reached.transpose (rp1243))) (by decide)⟩,
⟨p4321,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp1234)))) (by decide)⟩
]

theorem length4 (τ : Perm (Fin 4)) : Reached τ := covered table (by decide) τ
#print axioms length4
end PermanentMod.Frame41.Cert
