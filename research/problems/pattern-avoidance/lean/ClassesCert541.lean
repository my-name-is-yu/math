import ClassesRead41
namespace PermanentMod.Frame41.Cert
open Equiv
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
private def p321 : Perm (Fin 3) := mkPerm (![2,1,0]) (![2,1,0]) (by decide) (by decide)

private theorem rp321 : Reached p321 := rename .triple (by decide)

private def p12 : Perm (Fin 2) := mkPerm (![0,1]) (![0,1]) (by decide) (by decide)

private def p12345 : Perm (Fin 5) := mkPerm (![0,1,2,3,4]) (![0,1,2,3,4]) (by decide) (by decide)

private theorem rp12345 : Reached p12345 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p12⟩ : Frame 2) (Reached.reflect (rp321))) (by decide)

private def p21 : Perm (Fin 2) := mkPerm (![1,0]) (![1,0]) (by decide) (by decide)

private def p12354 : Perm (Fin 5) := mkPerm (![0,1,2,4,3]) (![0,1,2,4,3]) (by decide) (by decide)

private theorem rp12354 : Reached p12354 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p21⟩ : Frame 2) (Reached.reflect (rp321))) (by decide)

private def p3421 : Perm (Fin 4) := mkPerm (![2,3,1,0]) (![3,2,0,1]) (by decide) (by decide)

private theorem rp3421 : Reached p3421 := .window ⟨![0,2,3],by decide,by decide⟩ ⟨![(1,2),(3,0),(2,1),(2,0)],by decide,by decide⟩

private def p1 : Perm (Fin 1) := mkPerm (![0]) (![0]) (by decide) (by decide)

private def p12435 : Perm (Fin 5) := mkPerm (![0,1,3,2,4]) (![0,1,3,2,4]) (by decide) (by decide)

private theorem rp12435 : Reached p12435 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p1⟩ : Frame 1) (Reached.reflect (Reached.transpose (rp3421)))) (by decide)

private def p2431 : Perm (Fin 4) := mkPerm (![1,3,2,0]) (![3,0,2,1]) (by decide) (by decide)

private theorem rp2431 : Reached p2431 := .window ⟨![1,2,3],by decide,by decide⟩ ⟨![(1,1),(1,2),(2,1),(2,0)],by decide,by decide⟩

private def p12453 : Perm (Fin 5) := mkPerm (![0,1,3,4,2]) (![0,1,4,2,3]) (by decide) (by decide)

private theorem rp12453 : Reached p12453 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.transpose (Reached.reflect (Reached.transpose (rp2431))))) (by decide)

private def p12534 : Perm (Fin 5) := mkPerm (![0,1,4,2,3]) (![0,1,3,4,2]) (by decide) (by decide)

private def p12543 : Perm (Fin 5) := mkPerm (![0,1,4,3,2]) (![0,1,4,3,2]) (by decide) (by decide)

private theorem rp12543 : Reached p12543 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (rp321)) (by decide)

private def p13245 : Perm (Fin 5) := mkPerm (![0,2,1,3,4]) (![0,2,1,3,4]) (by decide) (by decide)

private def p2143 : Perm (Fin 4) := mkPerm (![1,0,3,2]) (![1,0,3,2]) (by decide) (by decide)

private theorem rp2143 : Reached p2143 := rename .pairs (by decide)

private def p13254 : Perm (Fin 5) := mkPerm (![0,2,1,4,3]) (![0,2,1,4,3]) (by decide) (by decide)

private theorem rp13254 : Reached p13254 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (rp2143)) (by decide)

private def p13425 : Perm (Fin 5) := mkPerm (![0,2,3,1,4]) (![0,3,1,2,4]) (by decide) (by decide)

private theorem rp13425 : Reached p13425 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p1⟩ : Frame 1) (Reached.transpose (Reached.reflect (Reached.transpose (rp2431))))) (by decide)

private def p13452 : Perm (Fin 5) := mkPerm (![0,2,3,4,1]) (![0,4,1,2,3]) (by decide) (by decide)

private theorem rp13452 : Reached p13452 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (Reached.reflect (rp321))) (by decide)

private def p3142 : Perm (Fin 4) := mkPerm (![2,0,3,1]) (![1,3,0,2]) (by decide) (by decide)

private theorem rp3142 : Reached p3142 := .spiral (η:=p3142) (by unfold Classes39.Spiral.forbidden; decide) ⟨![0,1,2,3],by decide,by decide⟩ ⟨![(3,1),(4,1),(5,1),(4,0)],by decide,by decide⟩

private def p13524 : Perm (Fin 5) := mkPerm (![0,2,4,1,3]) (![0,3,1,4,2]) (by decide) (by decide)

private theorem rp13524 : Reached p13524 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.reflect (rp3142))) (by decide)

private def p13542 : Perm (Fin 5) := mkPerm (![0,2,4,3,1]) (![0,4,1,3,2]) (by decide) (by decide)

private theorem rp13542 : Reached p13542 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (rp2431)) (by decide)

private def p14235 : Perm (Fin 5) := mkPerm (![0,3,1,2,4]) (![0,2,3,1,4]) (by decide) (by decide)

private def p14253 : Perm (Fin 5) := mkPerm (![0,3,1,4,2]) (![0,2,4,1,3]) (by decide) (by decide)

private def p14325 : Perm (Fin 5) := mkPerm (![0,3,2,1,4]) (![0,3,2,1,4]) (by decide) (by decide)

private theorem rp14325 : Reached p14325 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p12⟩ : Frame 2) (rp321)) (by decide)

private def p14352 : Perm (Fin 5) := mkPerm (![0,3,2,4,1]) (![0,4,2,1,3]) (by decide) (by decide)

private theorem rp14352 : Reached p14352 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.reflect (Reached.transpose (Reached.reflect (rp2431))))) (by decide)

private def p14523 : Perm (Fin 5) := mkPerm (![0,3,4,1,2]) (![0,3,4,1,2]) (by decide) (by decide)

private theorem rp14523 : Reached p14523 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.reflect (rp2143))) (by decide)

private def p14532 : Perm (Fin 5) := mkPerm (![0,3,4,2,1]) (![0,4,3,1,2]) (by decide) (by decide)

private theorem rp14532 : Reached p14532 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (rp3421)) (by decide)

private def p15234 : Perm (Fin 5) := mkPerm (![0,4,1,2,3]) (![0,2,3,4,1]) (by decide) (by decide)

private def p15243 : Perm (Fin 5) := mkPerm (![0,4,1,3,2]) (![0,2,4,3,1]) (by decide) (by decide)

private def p15324 : Perm (Fin 5) := mkPerm (![0,4,2,1,3]) (![0,3,2,4,1]) (by decide) (by decide)

private def p4231 : Perm (Fin 4) := mkPerm (![3,1,2,0]) (![3,1,2,0]) (by decide) (by decide)

private theorem rp4231 : Reached p4231 := .tiles ⟨0,1,3,by decide⟩ ⟨fun _ => false,![((1,2),0),((2,1),0),((2,1),1),((2,0),0)],by decide,by decide⟩

private def p15342 : Perm (Fin 5) := mkPerm (![0,4,2,3,1]) (![0,4,2,3,1]) (by decide) (by decide)

private theorem rp15342 : Reached p15342 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (rp4231)) (by decide)

private def p15423 : Perm (Fin 5) := mkPerm (![0,4,3,1,2]) (![0,3,4,2,1]) (by decide) (by decide)

private def p15432 : Perm (Fin 5) := mkPerm (![0,4,3,2,1]) (![0,4,3,2,1]) (by decide) (by decide)

private theorem rp15432 : Reached p15432 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (rp321)) (by decide)

private def p21345 : Perm (Fin 5) := mkPerm (![1,0,2,3,4]) (![1,0,2,3,4]) (by decide) (by decide)

private def p45312 : Perm (Fin 5) := mkPerm (![3,4,2,0,1]) (![3,4,2,0,1]) (by decide) (by decide)

private def p3412 : Perm (Fin 4) := mkPerm (![2,3,0,1]) (![2,3,0,1]) (by decide) (by decide)

private theorem rp45312 : Reached p45312 := .spiral (η:=p3412) (by unfold Classes39.Spiral.forbidden; decide) ⟨![0,1,3,4],by decide,by decide⟩ ⟨![(2,1),(2,0),(3,1),(4,1),(4,0)],by decide,by decide⟩

private def p21354 : Perm (Fin 5) := mkPerm (![1,0,2,4,3]) (![1,0,2,4,3]) (by decide) (by decide)

private theorem rp21354 : Reached p21354 := rename (Reached.reflect (rp45312)) (by decide)

private def p21435 : Perm (Fin 5) := mkPerm (![1,0,3,2,4]) (![1,0,3,2,4]) (by decide) (by decide)

private def p45132 : Perm (Fin 5) := mkPerm (![3,4,0,2,1]) (![2,4,3,0,1]) (by decide) (by decide)

private theorem rp45132 : Reached p45132 := .window ⟨![0,3,4],by decide,by decide⟩ ⟨![(3,1),(3,2),(2,2),(4,0),(4,1)],by decide,by decide⟩

private def p21453 : Perm (Fin 5) := mkPerm (![1,0,3,4,2]) (![1,0,4,2,3]) (by decide) (by decide)

private theorem rp21453 : Reached p21453 := rename (Reached.transpose (Reached.reflect (rp45132))) (by decide)

private def p21534 : Perm (Fin 5) := mkPerm (![1,0,4,2,3]) (![1,0,3,4,2]) (by decide) (by decide)

private def p21543 : Perm (Fin 5) := mkPerm (![1,0,4,3,2]) (![1,0,4,3,2]) (by decide) (by decide)

private theorem rp21543 : Reached p21543 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (rp321)) (by decide)

private def p23145 : Perm (Fin 5) := mkPerm (![1,2,0,3,4]) (![2,0,1,3,4]) (by decide) (by decide)

private def p23154 : Perm (Fin 5) := mkPerm (![1,2,0,4,3]) (![2,0,1,4,3]) (by decide) (by decide)

private def p23415 : Perm (Fin 5) := mkPerm (![1,2,3,0,4]) (![3,0,1,2,4]) (by decide) (by decide)

private def p23451 : Perm (Fin 5) := mkPerm (![1,2,3,4,0]) (![4,0,1,2,3]) (by decide) (by decide)

private def p41532 : Perm (Fin 5) := mkPerm (![3,0,4,2,1]) (![1,4,3,0,2]) (by decide) (by decide)

private theorem rp41532 : Reached p41532 := .window ⟨![0,3,4],by decide,by decide⟩ ⟨![(1,2),(0,2),(3,0),(2,1),(2,0)],by decide,by decide⟩

private def p23514 : Perm (Fin 5) := mkPerm (![1,2,4,0,3]) (![3,0,1,4,2]) (by decide) (by decide)

private theorem rp23514 : Reached p23514 := rename (Reached.transpose (Reached.reflect (Reached.transpose (rp41532)))) (by decide)

private def p23541 : Perm (Fin 5) := mkPerm (![1,2,4,3,0]) (![4,0,1,3,2]) (by decide) (by decide)

private def p24135 : Perm (Fin 5) := mkPerm (![1,3,0,2,4]) (![2,0,3,1,4]) (by decide) (by decide)

private def p42513 : Perm (Fin 5) := mkPerm (![3,1,4,0,2]) (![3,1,4,0,2]) (by decide) (by decide)

private theorem rp42513 : Reached p42513 := .window ⟨![0,1,3],by decide,by decide⟩ ⟨![(5,0),(4,0),(5,1),(4,1),(4,2)],by decide,by decide⟩

private def p24153 : Perm (Fin 5) := mkPerm (![1,3,0,4,2]) (![2,0,4,1,3]) (by decide) (by decide)

private theorem rp24153 : Reached p24153 := rename (Reached.reflect (rp42513)) (by decide)

private def p24315 : Perm (Fin 5) := mkPerm (![1,3,2,0,4]) (![3,0,2,1,4]) (by decide) (by decide)

private def p24351 : Perm (Fin 5) := mkPerm (![1,3,2,4,0]) (![4,0,2,1,3]) (by decide) (by decide)

private def p25143 : Perm (Fin 5) := mkPerm (![1,4,0,3,2]) (![2,0,4,3,1]) (by decide) (by decide)

private theorem rp25143 : Reached p25143 := .window ⟨![1,3,4],by decide,by decide⟩ ⟨![(1,0),(1,2),(0,2),(2,1),(2,0)],by decide,by decide⟩

private def p24513 : Perm (Fin 5) := mkPerm (![1,3,4,0,2]) (![3,0,4,1,2]) (by decide) (by decide)

private theorem rp24513 : Reached p24513 := rename (Reached.transpose (Reached.reflect (rp25143))) (by decide)

private def p24531 : Perm (Fin 5) := mkPerm (![1,3,4,2,0]) (![4,0,3,1,2]) (by decide) (by decide)

private def p25134 : Perm (Fin 5) := mkPerm (![1,4,0,2,3]) (![2,0,3,4,1]) (by decide) (by decide)

private def p25314 : Perm (Fin 5) := mkPerm (![1,4,2,0,3]) (![3,0,2,4,1]) (by decide) (by decide)

private theorem rp25314 : Reached p25314 := .window ⟨![1,2,3],by decide,by decide⟩ ⟨![(1,1),(3,0),(2,1),(2,0),(2,2)],by decide,by decide⟩

private def p25341 : Perm (Fin 5) := mkPerm (![1,4,2,3,0]) (![4,0,2,3,1]) (by decide) (by decide)

private def p25413 : Perm (Fin 5) := mkPerm (![1,4,3,0,2]) (![3,0,4,2,1]) (by decide) (by decide)

private def p25431 : Perm (Fin 5) := mkPerm (![1,4,3,2,0]) (![4,0,3,2,1]) (by decide) (by decide)

private def p31245 : Perm (Fin 5) := mkPerm (![2,0,1,3,4]) (![1,2,0,3,4]) (by decide) (by decide)

private def p31254 : Perm (Fin 5) := mkPerm (![2,0,1,4,3]) (![1,2,0,4,3]) (by decide) (by decide)

private def p31425 : Perm (Fin 5) := mkPerm (![2,0,3,1,4]) (![1,3,0,2,4]) (by decide) (by decide)

private def p31452 : Perm (Fin 5) := mkPerm (![2,0,3,4,1]) (![1,4,0,2,3]) (by decide) (by decide)

private def p31524 : Perm (Fin 5) := mkPerm (![2,0,4,1,3]) (![1,3,0,4,2]) (by decide) (by decide)

private def p31542 : Perm (Fin 5) := mkPerm (![2,0,4,3,1]) (![1,4,0,3,2]) (by decide) (by decide)

private def p32145 : Perm (Fin 5) := mkPerm (![2,1,0,3,4]) (![2,1,0,3,4]) (by decide) (by decide)

private def p32154 : Perm (Fin 5) := mkPerm (![2,1,0,4,3]) (![2,1,0,4,3]) (by decide) (by decide)

private def p32415 : Perm (Fin 5) := mkPerm (![2,1,3,0,4]) (![3,1,0,2,4]) (by decide) (by decide)

private def p32451 : Perm (Fin 5) := mkPerm (![2,1,3,4,0]) (![4,1,0,2,3]) (by decide) (by decide)

private def p32514 : Perm (Fin 5) := mkPerm (![2,1,4,0,3]) (![3,1,0,4,2]) (by decide) (by decide)

private def p32541 : Perm (Fin 5) := mkPerm (![2,1,4,3,0]) (![4,1,0,3,2]) (by decide) (by decide)

private def p34125 : Perm (Fin 5) := mkPerm (![2,3,0,1,4]) (![2,3,0,1,4]) (by decide) (by decide)

private def p34152 : Perm (Fin 5) := mkPerm (![2,3,0,4,1]) (![2,4,0,1,3]) (by decide) (by decide)

private def p34215 : Perm (Fin 5) := mkPerm (![2,3,1,0,4]) (![3,2,0,1,4]) (by decide) (by decide)

private def p34251 : Perm (Fin 5) := mkPerm (![2,3,1,4,0]) (![4,2,0,1,3]) (by decide) (by decide)

private def p34512 : Perm (Fin 5) := mkPerm (![2,3,4,0,1]) (![3,4,0,1,2]) (by decide) (by decide)

private def p34521 : Perm (Fin 5) := mkPerm (![2,3,4,1,0]) (![4,3,0,1,2]) (by decide) (by decide)

private def p35124 : Perm (Fin 5) := mkPerm (![2,4,0,1,3]) (![2,3,0,4,1]) (by decide) (by decide)

private def p35142 : Perm (Fin 5) := mkPerm (![2,4,0,3,1]) (![2,4,0,3,1]) (by decide) (by decide)

private def p35214 : Perm (Fin 5) := mkPerm (![2,4,1,0,3]) (![3,2,0,4,1]) (by decide) (by decide)

private def p35241 : Perm (Fin 5) := mkPerm (![2,4,1,3,0]) (![4,2,0,3,1]) (by decide) (by decide)

private def p35412 : Perm (Fin 5) := mkPerm (![2,4,3,0,1]) (![3,4,0,2,1]) (by decide) (by decide)

private def p35421 : Perm (Fin 5) := mkPerm (![2,4,3,1,0]) (![4,3,0,2,1]) (by decide) (by decide)

private def p41235 : Perm (Fin 5) := mkPerm (![3,0,1,2,4]) (![1,2,3,0,4]) (by decide) (by decide)

private def p41253 : Perm (Fin 5) := mkPerm (![3,0,1,4,2]) (![1,2,4,0,3]) (by decide) (by decide)

private def p41325 : Perm (Fin 5) := mkPerm (![3,0,2,1,4]) (![1,3,2,0,4]) (by decide) (by decide)

private def p41352 : Perm (Fin 5) := mkPerm (![3,0,2,4,1]) (![1,4,2,0,3]) (by decide) (by decide)

private def p41523 : Perm (Fin 5) := mkPerm (![3,0,4,1,2]) (![1,3,4,0,2]) (by decide) (by decide)

private def p42135 : Perm (Fin 5) := mkPerm (![3,1,0,2,4]) (![2,1,3,0,4]) (by decide) (by decide)

private def p42153 : Perm (Fin 5) := mkPerm (![3,1,0,4,2]) (![2,1,4,0,3]) (by decide) (by decide)

private def p42315 : Perm (Fin 5) := mkPerm (![3,1,2,0,4]) (![3,1,2,0,4]) (by decide) (by decide)

private def p42351 : Perm (Fin 5) := mkPerm (![3,1,2,4,0]) (![4,1,2,0,3]) (by decide) (by decide)

private def p42531 : Perm (Fin 5) := mkPerm (![3,1,4,2,0]) (![4,1,3,0,2]) (by decide) (by decide)

private def p43125 : Perm (Fin 5) := mkPerm (![3,2,0,1,4]) (![2,3,1,0,4]) (by decide) (by decide)

private def p43152 : Perm (Fin 5) := mkPerm (![3,2,0,4,1]) (![2,4,1,0,3]) (by decide) (by decide)

private def p43215 : Perm (Fin 5) := mkPerm (![3,2,1,0,4]) (![3,2,1,0,4]) (by decide) (by decide)

private def p43251 : Perm (Fin 5) := mkPerm (![3,2,1,4,0]) (![4,2,1,0,3]) (by decide) (by decide)

private def p43512 : Perm (Fin 5) := mkPerm (![3,2,4,0,1]) (![3,4,1,0,2]) (by decide) (by decide)

private def p43521 : Perm (Fin 5) := mkPerm (![3,2,4,1,0]) (![4,3,1,0,2]) (by decide) (by decide)

private def p45123 : Perm (Fin 5) := mkPerm (![3,4,0,1,2]) (![2,3,4,0,1]) (by decide) (by decide)

private def p45213 : Perm (Fin 5) := mkPerm (![3,4,1,0,2]) (![3,2,4,0,1]) (by decide) (by decide)

private def p45231 : Perm (Fin 5) := mkPerm (![3,4,1,2,0]) (![4,2,3,0,1]) (by decide) (by decide)

private def p45321 : Perm (Fin 5) := mkPerm (![3,4,2,1,0]) (![4,3,2,0,1]) (by decide) (by decide)

private def p51234 : Perm (Fin 5) := mkPerm (![4,0,1,2,3]) (![1,2,3,4,0]) (by decide) (by decide)

private def p51243 : Perm (Fin 5) := mkPerm (![4,0,1,3,2]) (![1,2,4,3,0]) (by decide) (by decide)

private def p51324 : Perm (Fin 5) := mkPerm (![4,0,2,1,3]) (![1,3,2,4,0]) (by decide) (by decide)

private def p51342 : Perm (Fin 5) := mkPerm (![4,0,2,3,1]) (![1,4,2,3,0]) (by decide) (by decide)

private def p51423 : Perm (Fin 5) := mkPerm (![4,0,3,1,2]) (![1,3,4,2,0]) (by decide) (by decide)

private def p51432 : Perm (Fin 5) := mkPerm (![4,0,3,2,1]) (![1,4,3,2,0]) (by decide) (by decide)

private def p52134 : Perm (Fin 5) := mkPerm (![4,1,0,2,3]) (![2,1,3,4,0]) (by decide) (by decide)

private def p52143 : Perm (Fin 5) := mkPerm (![4,1,0,3,2]) (![2,1,4,3,0]) (by decide) (by decide)

private def p52314 : Perm (Fin 5) := mkPerm (![4,1,2,0,3]) (![3,1,2,4,0]) (by decide) (by decide)

private def p52341 : Perm (Fin 5) := mkPerm (![4,1,2,3,0]) (![4,1,2,3,0]) (by decide) (by decide)

private def p52413 : Perm (Fin 5) := mkPerm (![4,1,3,0,2]) (![3,1,4,2,0]) (by decide) (by decide)

private def p52431 : Perm (Fin 5) := mkPerm (![4,1,3,2,0]) (![4,1,3,2,0]) (by decide) (by decide)

private def p53124 : Perm (Fin 5) := mkPerm (![4,2,0,1,3]) (![2,3,1,4,0]) (by decide) (by decide)

private def p53142 : Perm (Fin 5) := mkPerm (![4,2,0,3,1]) (![2,4,1,3,0]) (by decide) (by decide)

private def p53214 : Perm (Fin 5) := mkPerm (![4,2,1,0,3]) (![3,2,1,4,0]) (by decide) (by decide)

private def p53241 : Perm (Fin 5) := mkPerm (![4,2,1,3,0]) (![4,2,1,3,0]) (by decide) (by decide)

private def p53412 : Perm (Fin 5) := mkPerm (![4,2,3,0,1]) (![3,4,1,2,0]) (by decide) (by decide)

private def p53421 : Perm (Fin 5) := mkPerm (![4,2,3,1,0]) (![4,3,1,2,0]) (by decide) (by decide)

private def p54123 : Perm (Fin 5) := mkPerm (![4,3,0,1,2]) (![2,3,4,1,0]) (by decide) (by decide)

private def p54132 : Perm (Fin 5) := mkPerm (![4,3,0,2,1]) (![2,4,3,1,0]) (by decide) (by decide)

private def p54213 : Perm (Fin 5) := mkPerm (![4,3,1,0,2]) (![3,2,4,1,0]) (by decide) (by decide)

private def p54231 : Perm (Fin 5) := mkPerm (![4,3,1,2,0]) (![4,2,3,1,0]) (by decide) (by decide)

private def p54312 : Perm (Fin 5) := mkPerm (![4,3,2,0,1]) (![3,4,2,1,0]) (by decide) (by decide)

private def p54321 : Perm (Fin 5) := mkPerm (![4,3,2,1,0]) (![4,3,2,1,0]) (by decide) (by decide)

private def table : List {p : Perm (Fin 5) // Reached p} := [
⟨p12345,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp12345))))) (by decide)⟩,
⟨p12354,rename (Reached.transpose (rp12354)) (by decide)⟩,
⟨p12435,rename (Reached.transpose (rp12435)) (by decide)⟩,
⟨p12453,rename (rp12453) (by decide)⟩,
⟨p12534,rename (Reached.transpose (rp12453)) (by decide)⟩,
⟨p12543,rename (Reached.transpose (rp12543)) (by decide)⟩,
⟨p13245,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp12435))))) (by decide)⟩,
⟨p13254,rename (Reached.transpose (rp13254)) (by decide)⟩,
⟨p13425,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp13425)))) (by decide)⟩,
⟨p13452,rename (rp13452) (by decide)⟩,
⟨p13524,rename (rp13524) (by decide)⟩,
⟨p13542,rename (rp13542) (by decide)⟩,
⟨p14235,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp13425))))) (by decide)⟩,
⟨p14253,rename (Reached.transpose (rp13524)) (by decide)⟩,
⟨p14325,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp14325))))) (by decide)⟩,
⟨p14352,rename (rp14352) (by decide)⟩,
⟨p14523,rename (Reached.transpose (rp14523)) (by decide)⟩,
⟨p14532,rename (rp14532) (by decide)⟩,
⟨p15234,rename (Reached.transpose (rp13452)) (by decide)⟩,
⟨p15243,rename (Reached.transpose (rp13542)) (by decide)⟩,
⟨p15324,rename (Reached.transpose (rp14352)) (by decide)⟩,
⟨p15342,rename (Reached.transpose (rp15342)) (by decide)⟩,
⟨p15423,rename (Reached.transpose (rp14532)) (by decide)⟩,
⟨p15432,rename (Reached.transpose (rp15432)) (by decide)⟩,
⟨p21345,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp12354))))) (by decide)⟩,
⟨p21354,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp21354))))) (by decide)⟩,
⟨p21435,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp13254))))) (by decide)⟩,
⟨p21453,rename (rp21453) (by decide)⟩,
⟨p21534,rename (Reached.transpose (rp21453)) (by decide)⟩,
⟨p21543,rename (Reached.transpose (rp21543)) (by decide)⟩,
⟨p23145,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp12453)))) (by decide)⟩,
⟨p23154,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp21453)))) (by decide)⟩,
⟨p23415,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp13452)))) (by decide)⟩,
⟨p23451,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp15432)))) (by decide)⟩,
⟨p23514,rename (rp23514) (by decide)⟩,
⟨p23541,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp14532)))) (by decide)⟩,
⟨p24135,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp13524))))) (by decide)⟩,
⟨p24153,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp24153)))) (by decide)⟩,
⟨p24315,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp14352)))) (by decide)⟩,
⟨p24351,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp15342)))) (by decide)⟩,
⟨p24513,rename (rp24513) (by decide)⟩,
⟨p24531,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp13542)))) (by decide)⟩,
⟨p25134,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp23514))))) (by decide)⟩,
⟨p25143,rename (Reached.reflect (Reached.transpose (rp24513))) (by decide)⟩,
⟨p25314,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp25314))))) (by decide)⟩,
⟨p25341,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp14352)))) (by decide)⟩,
⟨p25413,rename (Reached.reflect (Reached.transpose (rp23514))) (by decide)⟩,
⟨p25431,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp13452)))) (by decide)⟩,
⟨p31245,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp12453))))) (by decide)⟩,
⟨p31254,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp21453))))) (by decide)⟩,
⟨p31425,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp13524)))) (by decide)⟩,
⟨p31452,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp23514)))) (by decide)⟩,
⟨p31524,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp24153))))) (by decide)⟩,
⟨p31542,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp24513)))) (by decide)⟩,
⟨p32145,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp12543))))) (by decide)⟩,
⟨p32154,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp21543))))) (by decide)⟩,
⟨p32415,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp13542)))) (by decide)⟩,
⟨p32451,rename (Reached.transpose (Reached.reflect (rp14532))) (by decide)⟩,
⟨p32514,rename (Reached.transpose (Reached.reflect (rp24513))) (by decide)⟩,
⟨p32541,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp14523)))) (by decide)⟩,
⟨p34125,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp14523))))) (by decide)⟩,
⟨p34152,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp24513)))) (by decide)⟩,
⟨p34215,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp14532)))) (by decide)⟩,
⟨p34251,rename (Reached.transpose (Reached.reflect (rp13542))) (by decide)⟩,
⟨p34512,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp21543)))) (by decide)⟩,
⟨p34521,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp12543)))) (by decide)⟩,
⟨p35124,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp24513))))) (by decide)⟩,
⟨p35142,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp24153)))) (by decide)⟩,
⟨p35214,rename (Reached.transpose (Reached.reflect (rp23514))) (by decide)⟩,
⟨p35241,rename (Reached.transpose (Reached.reflect (rp13524))) (by decide)⟩,
⟨p35412,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp21453)))) (by decide)⟩,
⟨p35421,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp12453)))) (by decide)⟩,
⟨p41235,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp13452))))) (by decide)⟩,
⟨p41253,rename (Reached.transpose (rp23514)) (by decide)⟩,
⟨p41325,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp14352))))) (by decide)⟩,
⟨p41352,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp25314)))) (by decide)⟩,
⟨p41523,rename (Reached.transpose (rp24513)) (by decide)⟩,
⟨p41532,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp23514)))) (by decide)⟩,
⟨p42135,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp13542))))) (by decide)⟩,
⟨p42153,rename (Reached.reflect (rp24513)) (by decide)⟩,
⟨p42315,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp15342))))) (by decide)⟩,
⟨p42351,rename (Reached.transpose (Reached.reflect (rp14352))) (by decide)⟩,
⟨p42513,rename (Reached.transpose (Reached.reflect (rp24153))) (by decide)⟩,
⟨p42531,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp13524)))) (by decide)⟩,
⟨p43125,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp14532))))) (by decide)⟩,
⟨p43152,rename (Reached.reflect (rp23514)) (by decide)⟩,
⟨p43215,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp15432))))) (by decide)⟩,
⟨p43251,rename (Reached.transpose (Reached.reflect (rp13452))) (by decide)⟩,
⟨p43512,rename (Reached.transpose (Reached.reflect (rp21453))) (by decide)⟩,
⟨p43521,rename (Reached.transpose (Reached.reflect (rp12453))) (by decide)⟩,
⟨p45123,rename (Reached.reflect (Reached.transpose (rp21543))) (by decide)⟩,
⟨p45132,rename (Reached.reflect (Reached.transpose (rp21453))) (by decide)⟩,
⟨p45213,rename (Reached.reflect (rp21453)) (by decide)⟩,
⟨p45231,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp13254)))) (by decide)⟩,
⟨p45312,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp21354)))) (by decide)⟩,
⟨p45321,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp12354)))) (by decide)⟩,
⟨p51234,rename (Reached.reflect (Reached.transpose (rp15432))) (by decide)⟩,
⟨p51243,rename (Reached.reflect (Reached.transpose (rp14532))) (by decide)⟩,
⟨p51324,rename (Reached.reflect (Reached.transpose (rp15342))) (by decide)⟩,
⟨p51342,rename (Reached.reflect (Reached.transpose (rp14352))) (by decide)⟩,
⟨p51423,rename (Reached.reflect (Reached.transpose (rp13542))) (by decide)⟩,
⟨p51432,rename (Reached.reflect (Reached.transpose (rp13452))) (by decide)⟩,
⟨p52134,rename (Reached.reflect (rp14532)) (by decide)⟩,
⟨p52143,rename (Reached.reflect (Reached.transpose (rp14523))) (by decide)⟩,
⟨p52314,rename (Reached.reflect (rp14352)) (by decide)⟩,
⟨p52341,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp14325)))) (by decide)⟩,
⟨p52413,rename (Reached.reflect (Reached.transpose (rp13524))) (by decide)⟩,
⟨p52431,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp13425)))) (by decide)⟩,
⟨p53124,rename (Reached.reflect (rp13542)) (by decide)⟩,
⟨p53142,rename (Reached.reflect (rp13524)) (by decide)⟩,
⟨p53214,rename (Reached.reflect (rp13452)) (by decide)⟩,
⟨p53241,rename (Reached.transpose (Reached.reflect (rp13425))) (by decide)⟩,
⟨p53412,rename (Reached.reflect (Reached.transpose (rp13254))) (by decide)⟩,
⟨p53421,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp12435)))) (by decide)⟩,
⟨p54123,rename (Reached.reflect (Reached.transpose (rp12543))) (by decide)⟩,
⟨p54132,rename (Reached.reflect (Reached.transpose (rp12453))) (by decide)⟩,
⟨p54213,rename (Reached.reflect (rp12453)) (by decide)⟩,
⟨p54231,rename (Reached.reflect (Reached.transpose (rp12435))) (by decide)⟩,
⟨p54312,rename (Reached.reflect (Reached.transpose (rp12354))) (by decide)⟩,
⟨p54321,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp12345)))) (by decide)⟩
]

theorem length5 (τ : Perm (Fin 5)) : Reached τ := covered table (by decide) τ
#print axioms length5
end PermanentMod.Frame41.Cert
