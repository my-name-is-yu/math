import ClassesRead41
namespace PermanentMod.Frame41.Cert
open Equiv
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
private def p321 : Perm (Fin 3) := mkPerm (![2,1,0]) (![2,1,0]) (by decide) (by decide)

private theorem rp321 : Reached p321 := rename .triple (by decide)

private def p123 : Perm (Fin 3) := mkPerm (![0,1,2]) (![0,1,2]) (by decide) (by decide)

private def p123456 : Perm (Fin 6) := mkPerm (![0,1,2,3,4,5]) (![0,1,2,3,4,5]) (by decide) (by decide)

private theorem rp123456 : Reached p123456 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p123⟩ : Frame 3) (Reached.reflect (rp321))) (by decide)

private def p132 : Perm (Fin 3) := mkPerm (![0,2,1]) (![0,2,1]) (by decide) (by decide)

private def p123465 : Perm (Fin 6) := mkPerm (![0,1,2,3,5,4]) (![0,1,2,3,5,4]) (by decide) (by decide)

private theorem rp123465 : Reached p123465 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p132⟩ : Frame 3) (Reached.reflect (rp321))) (by decide)

private def p213 : Perm (Fin 3) := mkPerm (![1,0,2]) (![1,0,2]) (by decide) (by decide)

private def p123546 : Perm (Fin 6) := mkPerm (![0,1,2,4,3,5]) (![0,1,2,4,3,5]) (by decide) (by decide)

private theorem rp123546 : Reached p123546 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p213⟩ : Frame 3) (Reached.reflect (rp321))) (by decide)

private def p231 : Perm (Fin 3) := mkPerm (![1,2,0]) (![2,0,1]) (by decide) (by decide)

private def p123564 : Perm (Fin 6) := mkPerm (![0,1,2,4,5,3]) (![0,1,2,5,3,4]) (by decide) (by decide)

private theorem rp123564 : Reached p123564 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p231⟩ : Frame 3) (Reached.reflect (rp321))) (by decide)

private def p123645 : Perm (Fin 6) := mkPerm (![0,1,2,5,3,4]) (![0,1,2,4,5,3]) (by decide) (by decide)

private def p123654 : Perm (Fin 6) := mkPerm (![0,1,2,5,4,3]) (![0,1,2,5,4,3]) (by decide) (by decide)

private theorem rp123654 : Reached p123654 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p321⟩ : Frame 3) (Reached.reflect (rp321))) (by decide)

private def p3421 : Perm (Fin 4) := mkPerm (![2,3,1,0]) (![3,2,0,1]) (by decide) (by decide)

private theorem rp3421 : Reached p3421 := .window ⟨![0,2,3],by decide,by decide⟩ ⟨![(1,2),(3,0),(2,1),(2,0)],by decide,by decide⟩

private def p12 : Perm (Fin 2) := mkPerm (![0,1]) (![0,1]) (by decide) (by decide)

private def p124356 : Perm (Fin 6) := mkPerm (![0,1,3,2,4,5]) (![0,1,3,2,4,5]) (by decide) (by decide)

private theorem rp124356 : Reached p124356 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p12⟩ : Frame 2) (Reached.reflect (Reached.transpose (rp3421)))) (by decide)

private def p2143 : Perm (Fin 4) := mkPerm (![1,0,3,2]) (![1,0,3,2]) (by decide) (by decide)

private theorem rp2143 : Reached p2143 := rename .pairs (by decide)

private def p124365 : Perm (Fin 6) := mkPerm (![0,1,3,2,5,4]) (![0,1,3,2,5,4]) (by decide) (by decide)

private theorem rp124365 : Reached p124365 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (rp2143)) (by decide)

private def p2431 : Perm (Fin 4) := mkPerm (![1,3,2,0]) (![3,0,2,1]) (by decide) (by decide)

private theorem rp2431 : Reached p2431 := .window ⟨![1,2,3],by decide,by decide⟩ ⟨![(1,1),(1,2),(2,1),(2,0)],by decide,by decide⟩

private def p124536 : Perm (Fin 6) := mkPerm (![0,1,3,4,2,5]) (![0,1,4,2,3,5]) (by decide) (by decide)

private theorem rp124536 : Reached p124536 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p12⟩ : Frame 2) (Reached.transpose (Reached.reflect (Reached.transpose (rp2431))))) (by decide)

private def p124563 : Perm (Fin 6) := mkPerm (![0,1,3,4,5,2]) (![0,1,5,2,3,4]) (by decide) (by decide)

private theorem rp124563 : Reached p124563 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨3,by decide⟩,p123⟩ : Frame 3) (Reached.reflect (rp321))) (by decide)

private def p3142 : Perm (Fin 4) := mkPerm (![2,0,3,1]) (![1,3,0,2]) (by decide) (by decide)

private theorem rp3142 : Reached p3142 := .spiral (η:=p3142) (by unfold Classes39.Spiral.forbidden; decide) ⟨![0,1,2,3],by decide,by decide⟩ ⟨![(3,1),(4,1),(5,1),(4,0)],by decide,by decide⟩

private def p124635 : Perm (Fin 6) := mkPerm (![0,1,3,5,2,4]) (![0,1,4,2,5,3]) (by decide) (by decide)

private theorem rp124635 : Reached p124635 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (Reached.reflect (rp3142))) (by decide)

private def p124653 : Perm (Fin 6) := mkPerm (![0,1,3,5,4,2]) (![0,1,5,2,4,3]) (by decide) (by decide)

private theorem rp124653 : Reached p124653 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (rp2431)) (by decide)

private def p125346 : Perm (Fin 6) := mkPerm (![0,1,4,2,3,5]) (![0,1,3,4,2,5]) (by decide) (by decide)

private def p125364 : Perm (Fin 6) := mkPerm (![0,1,4,2,5,3]) (![0,1,3,5,2,4]) (by decide) (by decide)

private def p125436 : Perm (Fin 6) := mkPerm (![0,1,4,3,2,5]) (![0,1,4,3,2,5]) (by decide) (by decide)

private theorem rp125436 : Reached p125436 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p123⟩ : Frame 3) (rp321)) (by decide)

private def p125463 : Perm (Fin 6) := mkPerm (![0,1,4,3,5,2]) (![0,1,5,3,2,4]) (by decide) (by decide)

private theorem rp125463 : Reached p125463 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (Reached.reflect (Reached.transpose (Reached.reflect (rp2431))))) (by decide)

private def p125634 : Perm (Fin 6) := mkPerm (![0,1,4,5,2,3]) (![0,1,4,5,2,3]) (by decide) (by decide)

private theorem rp125634 : Reached p125634 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (Reached.reflect (rp2143))) (by decide)

private def p125643 : Perm (Fin 6) := mkPerm (![0,1,4,5,3,2]) (![0,1,5,4,2,3]) (by decide) (by decide)

private theorem rp125643 : Reached p125643 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (rp3421)) (by decide)

private def p126345 : Perm (Fin 6) := mkPerm (![0,1,5,2,3,4]) (![0,1,3,4,5,2]) (by decide) (by decide)

private def p126354 : Perm (Fin 6) := mkPerm (![0,1,5,2,4,3]) (![0,1,3,5,4,2]) (by decide) (by decide)

private def p126435 : Perm (Fin 6) := mkPerm (![0,1,5,3,2,4]) (![0,1,4,3,5,2]) (by decide) (by decide)

private def p4231 : Perm (Fin 4) := mkPerm (![3,1,2,0]) (![3,1,2,0]) (by decide) (by decide)

private theorem rp4231 : Reached p4231 := .tiles ⟨0,1,3,by decide⟩ ⟨fun _ => false,![((1,2),0),((2,1),0),((2,1),1),((2,0),0)],by decide,by decide⟩

private def p126453 : Perm (Fin 6) := mkPerm (![0,1,5,3,4,2]) (![0,1,5,3,4,2]) (by decide) (by decide)

private theorem rp126453 : Reached p126453 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (rp4231)) (by decide)

private def p126534 : Perm (Fin 6) := mkPerm (![0,1,5,4,2,3]) (![0,1,4,5,3,2]) (by decide) (by decide)

private def p126543 : Perm (Fin 6) := mkPerm (![0,1,5,4,3,2]) (![0,1,5,4,3,2]) (by decide) (by decide)

private theorem rp126543 : Reached p126543 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨3,by decide⟩,p123⟩ : Frame 3) (rp321)) (by decide)

private def p132456 : Perm (Fin 6) := mkPerm (![0,2,1,3,4,5]) (![0,2,1,3,4,5]) (by decide) (by decide)

private def p45312 : Perm (Fin 5) := mkPerm (![3,4,2,0,1]) (![3,4,2,0,1]) (by decide) (by decide)

private def p3412 : Perm (Fin 4) := mkPerm (![2,3,0,1]) (![2,3,0,1]) (by decide) (by decide)

private theorem rp45312 : Reached p45312 := .spiral (η:=p3412) (by unfold Classes39.Spiral.forbidden; decide) ⟨![0,1,3,4],by decide,by decide⟩ ⟨![(2,1),(2,0),(3,1),(4,1),(4,0)],by decide,by decide⟩

private def p1 : Perm (Fin 1) := mkPerm (![0]) (![0]) (by decide) (by decide)

private def p132465 : Perm (Fin 6) := mkPerm (![0,2,1,3,5,4]) (![0,2,1,3,5,4]) (by decide) (by decide)

private theorem rp132465 : Reached p132465 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.reflect (rp45312))) (by decide)

private def p132546 : Perm (Fin 6) := mkPerm (![0,2,1,4,3,5]) (![0,2,1,4,3,5]) (by decide) (by decide)

private theorem rp132546 : Reached p132546 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p12⟩ : Frame 2) (rp2143)) (by decide)

private def p45132 : Perm (Fin 5) := mkPerm (![3,4,0,2,1]) (![2,4,3,0,1]) (by decide) (by decide)

private theorem rp45132 : Reached p45132 := .window ⟨![0,3,4],by decide,by decide⟩ ⟨![(3,1),(3,2),(2,2),(4,0),(4,1)],by decide,by decide⟩

private def p132564 : Perm (Fin 6) := mkPerm (![0,2,1,4,5,3]) (![0,2,1,5,3,4]) (by decide) (by decide)

private theorem rp132564 : Reached p132564 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.transpose (Reached.reflect (rp45132)))) (by decide)

private def p132645 : Perm (Fin 6) := mkPerm (![0,2,1,5,3,4]) (![0,2,1,4,5,3]) (by decide) (by decide)

private def p132654 : Perm (Fin 6) := mkPerm (![0,2,1,5,4,3]) (![0,2,1,5,4,3]) (by decide) (by decide)

private theorem rp132654 : Reached p132654 := rename (Reached.enclose (⟨⟨3,by decide⟩,⟨3,by decide⟩,p132⟩ : Frame 3) (rp321)) (by decide)

private def p134256 : Perm (Fin 6) := mkPerm (![0,2,3,1,4,5]) (![0,3,1,2,4,5]) (by decide) (by decide)

private def p21 : Perm (Fin 2) := mkPerm (![1,0]) (![1,0]) (by decide) (by decide)

private def p134265 : Perm (Fin 6) := mkPerm (![0,2,3,1,5,4]) (![0,3,1,2,5,4]) (by decide) (by decide)

private theorem rp134265 : Reached p134265 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p21⟩ : Frame 2) (Reached.transpose (Reached.reflect (Reached.transpose (rp2431))))) (by decide)

private def p134526 : Perm (Fin 6) := mkPerm (![0,2,3,4,1,5]) (![0,4,1,2,3,5]) (by decide) (by decide)

private theorem rp134526 : Reached p134526 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p123⟩ : Frame 3) (Reached.reflect (rp321))) (by decide)

private def p134562 : Perm (Fin 6) := mkPerm (![0,2,3,4,5,1]) (![0,5,1,2,3,4]) (by decide) (by decide)

private theorem rp134562 : Reached p134562 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p132⟩ : Frame 3) (Reached.reflect (rp321))) (by decide)

private def p41532 : Perm (Fin 5) := mkPerm (![3,0,4,2,1]) (![1,4,3,0,2]) (by decide) (by decide)

private theorem rp41532 : Reached p41532 := .window ⟨![0,3,4],by decide,by decide⟩ ⟨![(1,2),(0,2),(3,0),(2,1),(2,0)],by decide,by decide⟩

private def p134625 : Perm (Fin 6) := mkPerm (![0,2,3,5,1,4]) (![0,4,1,2,5,3]) (by decide) (by decide)

private theorem rp134625 : Reached p134625 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.transpose (Reached.reflect (Reached.transpose (rp41532))))) (by decide)

private def p134652 : Perm (Fin 6) := mkPerm (![0,2,3,5,4,1]) (![0,5,1,2,4,3]) (by decide) (by decide)

private theorem rp134652 : Reached p134652 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (Reached.reflect (Reached.transpose (rp3421)))) (by decide)

private def p135246 : Perm (Fin 6) := mkPerm (![0,2,4,1,3,5]) (![0,3,1,4,2,5]) (by decide) (by decide)

private theorem rp135246 : Reached p135246 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p12⟩ : Frame 2) (Reached.reflect (rp3142))) (by decide)

private def p42513 : Perm (Fin 5) := mkPerm (![3,1,4,0,2]) (![3,1,4,0,2]) (by decide) (by decide)

private theorem rp42513 : Reached p42513 := .window ⟨![0,1,3],by decide,by decide⟩ ⟨![(5,0),(4,0),(5,1),(4,1),(4,2)],by decide,by decide⟩

private def p135264 : Perm (Fin 6) := mkPerm (![0,2,4,1,5,3]) (![0,3,1,5,2,4]) (by decide) (by decide)

private theorem rp135264 : Reached p135264 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.reflect (rp42513))) (by decide)

private def p135426 : Perm (Fin 6) := mkPerm (![0,2,4,3,1,5]) (![0,4,1,3,2,5]) (by decide) (by decide)

private theorem rp135426 : Reached p135426 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p12⟩ : Frame 2) (rp2431)) (by decide)

private def p135462 : Perm (Fin 6) := mkPerm (![0,2,4,3,5,1]) (![0,5,1,3,2,4]) (by decide) (by decide)

private theorem rp135462 : Reached p135462 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (Reached.reflect (rp4231))) (by decide)

private def p25143 : Perm (Fin 5) := mkPerm (![1,4,0,3,2]) (![2,0,4,3,1]) (by decide) (by decide)

private theorem rp25143 : Reached p25143 := .window ⟨![1,3,4],by decide,by decide⟩ ⟨![(1,0),(1,2),(0,2),(2,1),(2,0)],by decide,by decide⟩

private def p135624 : Perm (Fin 6) := mkPerm (![0,2,4,5,1,3]) (![0,4,1,5,2,3]) (by decide) (by decide)

private theorem rp135624 : Reached p135624 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.transpose (Reached.reflect (rp25143)))) (by decide)

private def p135642 : Perm (Fin 6) := mkPerm (![0,2,4,5,3,1]) (![0,5,1,4,2,3]) (by decide) (by decide)

private theorem rp135642 : Reached p135642 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (Reached.transpose (Reached.reflect (Reached.transpose (rp2431))))) (by decide)

private def p136245 : Perm (Fin 6) := mkPerm (![0,2,5,1,3,4]) (![0,3,1,4,5,2]) (by decide) (by decide)

private theorem rp136245 : Reached p136245 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.reflect (rp41532))) (by decide)

private def p136254 : Perm (Fin 6) := mkPerm (![0,2,5,1,4,3]) (![0,3,1,5,4,2]) (by decide) (by decide)

private theorem rp136254 : Reached p136254 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (rp25143)) (by decide)

private def p25314 : Perm (Fin 5) := mkPerm (![1,4,2,0,3]) (![3,0,2,4,1]) (by decide) (by decide)

private theorem rp25314 : Reached p25314 := .window ⟨![1,2,3],by decide,by decide⟩ ⟨![(1,1),(3,0),(2,1),(2,0),(2,2)],by decide,by decide⟩

private def p136425 : Perm (Fin 6) := mkPerm (![0,2,5,3,1,4]) (![0,4,1,3,5,2]) (by decide) (by decide)

private theorem rp136425 : Reached p136425 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (rp25314)) (by decide)

private def p136452 : Perm (Fin 6) := mkPerm (![0,2,5,3,4,1]) (![0,5,1,3,4,2]) (by decide) (by decide)

private theorem rp136452 : Reached p136452 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (Reached.reflect (Reached.transpose (rp2431)))) (by decide)

private def p136524 : Perm (Fin 6) := mkPerm (![0,2,5,4,1,3]) (![0,4,1,5,3,2]) (by decide) (by decide)

private theorem rp136524 : Reached p136524 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.transpose (rp41532))) (by decide)

private def p136542 : Perm (Fin 6) := mkPerm (![0,2,5,4,3,1]) (![0,5,1,4,3,2]) (by decide) (by decide)

private theorem rp136542 : Reached p136542 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨3,by decide⟩,p132⟩ : Frame 3) (rp321)) (by decide)

private def p142356 : Perm (Fin 6) := mkPerm (![0,3,1,2,4,5]) (![0,2,3,1,4,5]) (by decide) (by decide)

private def p142365 : Perm (Fin 6) := mkPerm (![0,3,1,2,5,4]) (![0,2,3,1,5,4]) (by decide) (by decide)

private def p142536 : Perm (Fin 6) := mkPerm (![0,3,1,4,2,5]) (![0,2,4,1,3,5]) (by decide) (by decide)

private def p142563 : Perm (Fin 6) := mkPerm (![0,3,1,4,5,2]) (![0,2,5,1,3,4]) (by decide) (by decide)

private def p142635 : Perm (Fin 6) := mkPerm (![0,3,1,5,2,4]) (![0,2,4,1,5,3]) (by decide) (by decide)

private def p142653 : Perm (Fin 6) := mkPerm (![0,3,1,5,4,2]) (![0,2,5,1,4,3]) (by decide) (by decide)

private def p143256 : Perm (Fin 6) := mkPerm (![0,3,2,1,4,5]) (![0,3,2,1,4,5]) (by decide) (by decide)

private def p143265 : Perm (Fin 6) := mkPerm (![0,3,2,1,5,4]) (![0,3,2,1,5,4]) (by decide) (by decide)

private theorem rp143265 : Reached p143265 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p132⟩ : Frame 3) (rp321)) (by decide)

private def p143526 : Perm (Fin 6) := mkPerm (![0,3,2,4,1,5]) (![0,4,2,1,3,5]) (by decide) (by decide)

private def p143562 : Perm (Fin 6) := mkPerm (![0,3,2,4,5,1]) (![0,5,2,1,3,4]) (by decide) (by decide)

private theorem rp143562 : Reached p143562 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (Reached.reflect (rp3421))) (by decide)

private def p143625 : Perm (Fin 6) := mkPerm (![0,3,2,5,1,4]) (![0,4,2,1,5,3]) (by decide) (by decide)

private theorem rp143625 : Reached p143625 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp25143)))))) (by decide)

private def p143652 : Perm (Fin 6) := mkPerm (![0,3,2,5,4,1]) (![0,5,2,1,4,3]) (by decide) (by decide)

private theorem rp143652 : Reached p143652 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (rp2143)) (by decide)

private def p145236 : Perm (Fin 6) := mkPerm (![0,3,4,1,2,5]) (![0,3,4,1,2,5]) (by decide) (by decide)

private theorem rp145236 : Reached p145236 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p12⟩ : Frame 2) (Reached.reflect (rp2143))) (by decide)

private def p145263 : Perm (Fin 6) := mkPerm (![0,3,4,1,5,2]) (![0,3,5,1,2,4]) (by decide) (by decide)

private theorem rp145263 : Reached p145263 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.transpose (Reached.reflect (Reached.transpose (rp25143))))) (by decide)

private def p145326 : Perm (Fin 6) := mkPerm (![0,3,4,2,1,5]) (![0,4,3,1,2,5]) (by decide) (by decide)

private theorem rp145326 : Reached p145326 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p12⟩ : Frame 2) (rp3421)) (by decide)

private def p145362 : Perm (Fin 6) := mkPerm (![0,3,4,2,5,1]) (![0,5,3,1,2,4]) (by decide) (by decide)

private theorem rp145362 : Reached p145362 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (Reached.transpose (Reached.reflect (rp2431)))) (by decide)

private def p145623 : Perm (Fin 6) := mkPerm (![0,3,4,5,1,2]) (![0,4,5,1,2,3]) (by decide) (by decide)

private theorem rp145623 : Reached p145623 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨3,by decide⟩,p123⟩ : Frame 3) (Reached.reflect (rp321))) (by decide)

private def p145632 : Perm (Fin 6) := mkPerm (![0,3,4,5,2,1]) (![0,5,4,1,2,3]) (by decide) (by decide)

private theorem rp145632 : Reached p145632 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨3,by decide⟩,p132⟩ : Frame 3) (Reached.reflect (rp321))) (by decide)

private def p146235 : Perm (Fin 6) := mkPerm (![0,3,5,1,2,4]) (![0,3,4,1,5,2]) (by decide) (by decide)

private def p146253 : Perm (Fin 6) := mkPerm (![0,3,5,1,4,2]) (![0,3,5,1,4,2]) (by decide) (by decide)

private theorem rp146253 : Reached p146253 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.reflect (Reached.transpose (Reached.reflect (rp42513))))) (by decide)

private def p146325 : Perm (Fin 6) := mkPerm (![0,3,5,2,1,4]) (![0,4,3,1,5,2]) (by decide) (by decide)

private theorem rp146325 : Reached p146325 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.reflect (Reached.transpose (Reached.reflect (rp41532))))) (by decide)

private def p146352 : Perm (Fin 6) := mkPerm (![0,3,5,2,4,1]) (![0,5,3,1,4,2]) (by decide) (by decide)

private theorem rp146352 : Reached p146352 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (Reached.reflect (rp3142))) (by decide)

private def p146523 : Perm (Fin 6) := mkPerm (![0,3,5,4,1,2]) (![0,4,5,1,3,2]) (by decide) (by decide)

private theorem rp146523 : Reached p146523 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.transpose (rp45132))) (by decide)

private def p146532 : Perm (Fin 6) := mkPerm (![0,3,5,4,2,1]) (![0,5,4,1,3,2]) (by decide) (by decide)

private theorem rp146532 : Reached p146532 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (rp2431)) (by decide)

private def p152346 : Perm (Fin 6) := mkPerm (![0,4,1,2,3,5]) (![0,2,3,4,1,5]) (by decide) (by decide)

private def p152364 : Perm (Fin 6) := mkPerm (![0,4,1,2,5,3]) (![0,2,3,5,1,4]) (by decide) (by decide)

private def p152436 : Perm (Fin 6) := mkPerm (![0,4,1,3,2,5]) (![0,2,4,3,1,5]) (by decide) (by decide)

private def p152463 : Perm (Fin 6) := mkPerm (![0,4,1,3,5,2]) (![0,2,5,3,1,4]) (by decide) (by decide)

private def p152634 : Perm (Fin 6) := mkPerm (![0,4,1,5,2,3]) (![0,2,4,5,1,3]) (by decide) (by decide)

private def p152643 : Perm (Fin 6) := mkPerm (![0,4,1,5,3,2]) (![0,2,5,4,1,3]) (by decide) (by decide)

private def p153246 : Perm (Fin 6) := mkPerm (![0,4,2,1,3,5]) (![0,3,2,4,1,5]) (by decide) (by decide)

private def p153264 : Perm (Fin 6) := mkPerm (![0,4,2,1,5,3]) (![0,3,2,5,1,4]) (by decide) (by decide)

private def p153426 : Perm (Fin 6) := mkPerm (![0,4,2,3,1,5]) (![0,4,2,3,1,5]) (by decide) (by decide)

private theorem rp153426 : Reached p153426 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p12⟩ : Frame 2) (rp4231)) (by decide)

private def p153462 : Perm (Fin 6) := mkPerm (![0,4,2,3,5,1]) (![0,5,2,3,1,4]) (by decide) (by decide)

private theorem rp153462 : Reached p153462 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (Reached.reflect (rp2431))) (by decide)

private def p153624 : Perm (Fin 6) := mkPerm (![0,4,2,5,1,3]) (![0,4,2,5,1,3]) (by decide) (by decide)

private theorem rp153624 : Reached p153624 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (rp42513)) (by decide)

private def p153642 : Perm (Fin 6) := mkPerm (![0,4,2,5,3,1]) (![0,5,2,4,1,3]) (by decide) (by decide)

private theorem rp153642 : Reached p153642 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (rp3142)) (by decide)

private def p154236 : Perm (Fin 6) := mkPerm (![0,4,3,1,2,5]) (![0,3,4,2,1,5]) (by decide) (by decide)

private def p154263 : Perm (Fin 6) := mkPerm (![0,4,3,1,5,2]) (![0,3,5,2,1,4]) (by decide) (by decide)

private def p154326 : Perm (Fin 6) := mkPerm (![0,4,3,2,1,5]) (![0,4,3,2,1,5]) (by decide) (by decide)

private theorem rp154326 : Reached p154326 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p123⟩ : Frame 3) (rp321)) (by decide)

private def p154362 : Perm (Fin 6) := mkPerm (![0,4,3,2,5,1]) (![0,5,3,2,1,4]) (by decide) (by decide)

private theorem rp154362 : Reached p154362 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p132⟩ : Frame 3) (rp321)) (by decide)

private def p154623 : Perm (Fin 6) := mkPerm (![0,4,3,5,1,2]) (![0,4,5,2,1,3]) (by decide) (by decide)

private theorem rp154623 : Reached p154623 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp45132)))))) (by decide)

private def p154632 : Perm (Fin 6) := mkPerm (![0,4,3,5,2,1]) (![0,5,4,2,1,3]) (by decide) (by decide)

private theorem rp154632 : Reached p154632 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (Reached.reflect (Reached.transpose (Reached.reflect (rp2431))))) (by decide)

private def p156234 : Perm (Fin 6) := mkPerm (![0,4,5,1,2,3]) (![0,3,4,5,1,2]) (by decide) (by decide)

private def p156243 : Perm (Fin 6) := mkPerm (![0,4,5,1,3,2]) (![0,3,5,4,1,2]) (by decide) (by decide)

private def p156324 : Perm (Fin 6) := mkPerm (![0,4,5,2,1,3]) (![0,4,3,5,1,2]) (by decide) (by decide)

private def p156342 : Perm (Fin 6) := mkPerm (![0,4,5,2,3,1]) (![0,5,3,4,1,2]) (by decide) (by decide)

private theorem rp156342 : Reached p156342 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (Reached.reflect (rp2143))) (by decide)

private def p156423 : Perm (Fin 6) := mkPerm (![0,4,5,3,1,2]) (![0,4,5,3,1,2]) (by decide) (by decide)

private theorem rp156423 : Reached p156423 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (rp45312)) (by decide)

private def p156432 : Perm (Fin 6) := mkPerm (![0,4,5,3,2,1]) (![0,5,4,3,1,2]) (by decide) (by decide)

private theorem rp156432 : Reached p156432 := rename (Reached.enclose (⟨⟨3,by decide⟩,⟨1,by decide⟩,p123⟩ : Frame 3) (rp321)) (by decide)

private def p162345 : Perm (Fin 6) := mkPerm (![0,5,1,2,3,4]) (![0,2,3,4,5,1]) (by decide) (by decide)

private def p162354 : Perm (Fin 6) := mkPerm (![0,5,1,2,4,3]) (![0,2,3,5,4,1]) (by decide) (by decide)

private def p162435 : Perm (Fin 6) := mkPerm (![0,5,1,3,2,4]) (![0,2,4,3,5,1]) (by decide) (by decide)

private def p162453 : Perm (Fin 6) := mkPerm (![0,5,1,3,4,2]) (![0,2,5,3,4,1]) (by decide) (by decide)

private def p162534 : Perm (Fin 6) := mkPerm (![0,5,1,4,2,3]) (![0,2,4,5,3,1]) (by decide) (by decide)

private def p162543 : Perm (Fin 6) := mkPerm (![0,5,1,4,3,2]) (![0,2,5,4,3,1]) (by decide) (by decide)

private def p163245 : Perm (Fin 6) := mkPerm (![0,5,2,1,3,4]) (![0,3,2,4,5,1]) (by decide) (by decide)

private def p163254 : Perm (Fin 6) := mkPerm (![0,5,2,1,4,3]) (![0,3,2,5,4,1]) (by decide) (by decide)

private def p163425 : Perm (Fin 6) := mkPerm (![0,5,2,3,1,4]) (![0,4,2,3,5,1]) (by decide) (by decide)

private def p163452 : Perm (Fin 6) := mkPerm (![0,5,2,3,4,1]) (![0,5,2,3,4,1]) (by decide) (by decide)

private theorem rp163452 : Reached p163452 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p132⟩ : Frame 3) (Reached.reflect (rp321))) (by decide)

private def p163524 : Perm (Fin 6) := mkPerm (![0,5,2,4,1,3]) (![0,4,2,5,3,1]) (by decide) (by decide)

private def p163542 : Perm (Fin 6) := mkPerm (![0,5,2,4,3,1]) (![0,5,2,4,3,1]) (by decide) (by decide)

private theorem rp163542 : Reached p163542 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (Reached.transpose (rp2431))) (by decide)

private def p164235 : Perm (Fin 6) := mkPerm (![0,5,3,1,2,4]) (![0,3,4,2,5,1]) (by decide) (by decide)

private def p164253 : Perm (Fin 6) := mkPerm (![0,5,3,1,4,2]) (![0,3,5,2,4,1]) (by decide) (by decide)

private def p164325 : Perm (Fin 6) := mkPerm (![0,5,3,2,1,4]) (![0,4,3,2,5,1]) (by decide) (by decide)

private def p164352 : Perm (Fin 6) := mkPerm (![0,5,3,2,4,1]) (![0,5,3,2,4,1]) (by decide) (by decide)

private theorem rp164352 : Reached p164352 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨2,by decide⟩,p12⟩ : Frame 2) (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2431)))))) (by decide)

private def p164523 : Perm (Fin 6) := mkPerm (![0,5,3,4,1,2]) (![0,4,5,2,3,1]) (by decide) (by decide)

private def p164532 : Perm (Fin 6) := mkPerm (![0,5,3,4,2,1]) (![0,5,4,2,3,1]) (by decide) (by decide)

private theorem rp164532 : Reached p164532 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨1,by decide⟩,p12⟩ : Frame 2) (rp3421)) (by decide)

private def p165234 : Perm (Fin 6) := mkPerm (![0,5,4,1,2,3]) (![0,3,4,5,2,1]) (by decide) (by decide)

private def p165243 : Perm (Fin 6) := mkPerm (![0,5,4,1,3,2]) (![0,3,5,4,2,1]) (by decide) (by decide)

private def p165324 : Perm (Fin 6) := mkPerm (![0,5,4,2,1,3]) (![0,4,3,5,2,1]) (by decide) (by decide)

private def p165342 : Perm (Fin 6) := mkPerm (![0,5,4,2,3,1]) (![0,5,3,4,2,1]) (by decide) (by decide)

private def p165423 : Perm (Fin 6) := mkPerm (![0,5,4,3,1,2]) (![0,4,5,3,2,1]) (by decide) (by decide)

private def p165432 : Perm (Fin 6) := mkPerm (![0,5,4,3,2,1]) (![0,5,4,3,2,1]) (by decide) (by decide)

private theorem rp165432 : Reached p165432 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨3,by decide⟩,p132⟩ : Frame 3) (rp321)) (by decide)

private def p213456 : Perm (Fin 6) := mkPerm (![1,0,2,3,4,5]) (![1,0,2,3,4,5]) (by decide) (by decide)

private def p213465 : Perm (Fin 6) := mkPerm (![1,0,2,3,5,4]) (![1,0,2,3,5,4]) (by decide) (by decide)

private theorem rp213465 : Reached p213465 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p21⟩ : Frame 2) (Reached.reflect (rp3421))) (by decide)

private def p213546 : Perm (Fin 6) := mkPerm (![1,0,2,4,3,5]) (![1,0,2,4,3,5]) (by decide) (by decide)

private def p213564 : Perm (Fin 6) := mkPerm (![1,0,2,4,5,3]) (![1,0,2,5,3,4]) (by decide) (by decide)

private theorem rp213564 : Reached p213564 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (Reached.transpose (Reached.reflect (Reached.transpose (rp2431))))) (by decide)

private def p213645 : Perm (Fin 6) := mkPerm (![1,0,2,5,3,4]) (![1,0,2,4,5,3]) (by decide) (by decide)

private def p213654 : Perm (Fin 6) := mkPerm (![1,0,2,5,4,3]) (![1,0,2,5,4,3]) (by decide) (by decide)

private theorem rp213654 : Reached p213654 := rename (Reached.enclose (⟨⟨3,by decide⟩,⟨3,by decide⟩,p213⟩ : Frame 3) (rp321)) (by decide)

private def p214356 : Perm (Fin 6) := mkPerm (![1,0,3,2,4,5]) (![1,0,3,2,4,5]) (by decide) (by decide)

private def p214365 : Perm (Fin 6) := mkPerm (![1,0,3,2,5,4]) (![1,0,3,2,5,4]) (by decide) (by decide)

private theorem rp214365 : Reached p214365 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p21⟩ : Frame 2) (rp2143)) (by decide)

private def p214536 : Perm (Fin 6) := mkPerm (![1,0,3,4,2,5]) (![1,0,4,2,3,5]) (by decide) (by decide)

private def p214563 : Perm (Fin 6) := mkPerm (![1,0,3,4,5,2]) (![1,0,5,2,3,4]) (by decide) (by decide)

private theorem rp214563 : Reached p214563 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨3,by decide⟩,p213⟩ : Frame 3) (Reached.reflect (rp321))) (by decide)

private def p214635 : Perm (Fin 6) := mkPerm (![1,0,3,5,2,4]) (![1,0,4,2,5,3]) (by decide) (by decide)

private theorem rp214635 : Reached p214635 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (Reached.reflect (rp3142))) (by decide)

private def p214653 : Perm (Fin 6) := mkPerm (![1,0,3,5,4,2]) (![1,0,5,2,4,3]) (by decide) (by decide)

private theorem rp214653 : Reached p214653 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (rp2431)) (by decide)

private def p215346 : Perm (Fin 6) := mkPerm (![1,0,4,2,3,5]) (![1,0,3,4,2,5]) (by decide) (by decide)

private def p215364 : Perm (Fin 6) := mkPerm (![1,0,4,2,5,3]) (![1,0,3,5,2,4]) (by decide) (by decide)

private def p215436 : Perm (Fin 6) := mkPerm (![1,0,4,3,2,5]) (![1,0,4,3,2,5]) (by decide) (by decide)

private def p215463 : Perm (Fin 6) := mkPerm (![1,0,4,3,5,2]) (![1,0,5,3,2,4]) (by decide) (by decide)

private theorem rp215463 : Reached p215463 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (Reached.reflect (Reached.transpose (Reached.reflect (rp2431))))) (by decide)

private def p215634 : Perm (Fin 6) := mkPerm (![1,0,4,5,2,3]) (![1,0,4,5,2,3]) (by decide) (by decide)

private theorem rp215634 : Reached p215634 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (Reached.reflect (rp2143))) (by decide)

private def p215643 : Perm (Fin 6) := mkPerm (![1,0,4,5,3,2]) (![1,0,5,4,2,3]) (by decide) (by decide)

private theorem rp215643 : Reached p215643 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (rp3421)) (by decide)

private def p216345 : Perm (Fin 6) := mkPerm (![1,0,5,2,3,4]) (![1,0,3,4,5,2]) (by decide) (by decide)

private def p216354 : Perm (Fin 6) := mkPerm (![1,0,5,2,4,3]) (![1,0,3,5,4,2]) (by decide) (by decide)

private def p216435 : Perm (Fin 6) := mkPerm (![1,0,5,3,2,4]) (![1,0,4,3,5,2]) (by decide) (by decide)

private def p561324 : Perm (Fin 6) := mkPerm (![4,5,0,2,1,3]) (![2,4,3,5,0,1]) (by decide) (by decide)

private theorem rp561324 : Reached p561324 := .spiral (η:=p3412) (by unfold Classes39.Spiral.forbidden; decide) ⟨![0,1,2,3],by decide,by decide⟩ ⟨![(2,1),(2,0),(3,1),(2,2),(4,2),(1,2)],by decide,by decide⟩

private def p216453 : Perm (Fin 6) := mkPerm (![1,0,5,3,4,2]) (![1,0,5,3,4,2]) (by decide) (by decide)

private theorem rp216453 : Reached p216453 := rename (Reached.reflect (rp561324)) (by decide)

private def p216534 : Perm (Fin 6) := mkPerm (![1,0,5,4,2,3]) (![1,0,4,5,3,2]) (by decide) (by decide)

private def p216543 : Perm (Fin 6) := mkPerm (![1,0,5,4,3,2]) (![1,0,5,4,3,2]) (by decide) (by decide)

private theorem rp216543 : Reached p216543 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨3,by decide⟩,p213⟩ : Frame 3) (rp321)) (by decide)

private def p231456 : Perm (Fin 6) := mkPerm (![1,2,0,3,4,5]) (![2,0,1,3,4,5]) (by decide) (by decide)

private def p231465 : Perm (Fin 6) := mkPerm (![1,2,0,3,5,4]) (![2,0,1,3,5,4]) (by decide) (by decide)

private def p231546 : Perm (Fin 6) := mkPerm (![1,2,0,4,3,5]) (![2,0,1,4,3,5]) (by decide) (by decide)

private def p546213 : Perm (Fin 6) := mkPerm (![4,3,5,1,0,2]) (![4,3,5,1,0,2]) (by decide) (by decide)

private theorem rp546213 : Reached p546213 := .tall ⟨![0,1,3,4],by decide,by decide⟩

private def p231564 : Perm (Fin 6) := mkPerm (![1,2,0,4,5,3]) (![2,0,1,5,3,4]) (by decide) (by decide)

private theorem rp231564 : Reached p231564 := rename (Reached.reflect (rp546213)) (by decide)

private def p546132 : Perm (Fin 6) := mkPerm (![4,3,5,0,2,1]) (![3,5,4,1,0,2]) (by decide) (by decide)

private theorem rp546132 : Reached p546132 := .tall ⟨![0,1,4,5],by decide,by decide⟩

private def p231645 : Perm (Fin 6) := mkPerm (![1,2,0,5,3,4]) (![2,0,1,4,5,3]) (by decide) (by decide)

private theorem rp231645 : Reached p231645 := rename (Reached.reflect (rp546132)) (by decide)

private def p231654 : Perm (Fin 6) := mkPerm (![1,2,0,5,4,3]) (![2,0,1,5,4,3]) (by decide) (by decide)

private theorem rp231654 : Reached p231654 := rename (Reached.enclose (⟨⟨3,by decide⟩,⟨3,by decide⟩,p231⟩ : Frame 3) (rp321)) (by decide)

private def p234156 : Perm (Fin 6) := mkPerm (![1,2,3,0,4,5]) (![3,0,1,2,4,5]) (by decide) (by decide)

private def p234165 : Perm (Fin 6) := mkPerm (![1,2,3,0,5,4]) (![3,0,1,2,5,4]) (by decide) (by decide)

private def p234516 : Perm (Fin 6) := mkPerm (![1,2,3,4,0,5]) (![4,0,1,2,3,5]) (by decide) (by decide)

private def p234561 : Perm (Fin 6) := mkPerm (![1,2,3,4,5,0]) (![5,0,1,2,3,4]) (by decide) (by decide)

private def p312 : Perm (Fin 3) := mkPerm (![2,0,1]) (![1,2,0]) (by decide) (by decide)

private def p234615 : Perm (Fin 6) := mkPerm (![1,2,3,5,0,4]) (![4,0,1,2,5,3]) (by decide) (by decide)

private theorem rp234615 : Reached p234615 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨1,by decide⟩,p312⟩ : Frame 3) (Reached.reflect (rp321))) (by decide)

private def p234651 : Perm (Fin 6) := mkPerm (![1,2,3,5,4,0]) (![5,0,1,2,4,3]) (by decide) (by decide)

private def p235146 : Perm (Fin 6) := mkPerm (![1,2,4,0,3,5]) (![3,0,1,4,2,5]) (by decide) (by decide)

private def p542613 : Perm (Fin 6) := mkPerm (![4,3,1,5,0,2]) (![4,2,5,1,0,3]) (by decide) (by decide)

private theorem rp542613 : Reached p542613 := .tiles ⟨0,2,4,by decide⟩ ⟨fun x => decide (x=(5,0)),![((5,0),0),((5,0),1),((4,0),0),((5,1),0),((4,1),0),((4,2),0)],by decide,by decide⟩

private def p235164 : Perm (Fin 6) := mkPerm (![1,2,4,0,5,3]) (![3,0,1,5,2,4]) (by decide) (by decide)

private theorem rp235164 : Reached p235164 := rename (Reached.reflect (rp542613)) (by decide)

private def p235416 : Perm (Fin 6) := mkPerm (![1,2,4,3,0,5]) (![4,0,1,3,2,5]) (by decide) (by decide)

private def p235461 : Perm (Fin 6) := mkPerm (![1,2,4,3,5,0]) (![5,0,1,3,2,4]) (by decide) (by decide)

private def p542163 : Perm (Fin 6) := mkPerm (![4,3,1,0,5,2]) (![3,2,5,1,0,4]) (by decide) (by decide)

private theorem rp542163 : Reached p542163 := .tall ⟨![0,1,2,3],by decide,by decide⟩

private def p235614 : Perm (Fin 6) := mkPerm (![1,2,4,5,0,3]) (![4,0,1,5,2,3]) (by decide) (by decide)

private theorem rp235614 : Reached p235614 := rename (Reached.reflect (rp542163)) (by decide)

private def p235641 : Perm (Fin 6) := mkPerm (![1,2,4,5,3,0]) (![5,0,1,4,2,3]) (by decide) (by decide)

private def p541632 : Perm (Fin 6) := mkPerm (![4,3,0,5,2,1]) (![2,5,4,1,0,3]) (by decide) (by decide)

private theorem rp541632 : Reached p541632 := .tall ⟨![0,1,4,5],by decide,by decide⟩

private def p236145 : Perm (Fin 6) := mkPerm (![1,2,5,0,3,4]) (![3,0,1,4,5,2]) (by decide) (by decide)

private theorem rp236145 : Reached p236145 := rename (Reached.reflect (rp541632)) (by decide)

private def p412653 : Perm (Fin 6) := mkPerm (![3,0,1,5,4,2]) (![1,2,5,0,4,3]) (by decide) (by decide)

private theorem rp412653 : Reached p412653 := .window ⟨![3,4,5],by decide,by decide⟩ ⟨![(1,1),(0,1),(0,2),(3,0),(2,1),(2,0)],by decide,by decide⟩

private def p236154 : Perm (Fin 6) := mkPerm (![1,2,5,0,4,3]) (![3,0,1,5,4,2]) (by decide) (by decide)

private theorem rp236154 : Reached p236154 := rename (Reached.transpose (rp412653)) (by decide)

private def p236415 : Perm (Fin 6) := mkPerm (![1,2,5,3,0,4]) (![4,0,1,3,5,2]) (by decide) (by decide)

private theorem rp236415 : Reached p236415 := .tiles ⟨2,3,4,by decide⟩ ⟨fun _ => false,![((1,1),0),((1,1),1),((3,0),0),((2,1),0),((2,0),0),((2,2),0)],by decide,by decide⟩

private def p236451 : Perm (Fin 6) := mkPerm (![1,2,5,3,4,0]) (![5,0,1,3,4,2]) (by decide) (by decide)

private def p346215 : Perm (Fin 6) := mkPerm (![2,3,5,1,0,4]) (![4,3,0,1,5,2]) (by decide) (by decide)

private theorem rp346215 : Reached p346215 := .window ⟨![0,3,4],by decide,by decide⟩ ⟨![(3,1),(3,2),(5,0),(4,0),(4,1),(4,2)],by decide,by decide⟩

private def p236514 : Perm (Fin 6) := mkPerm (![1,2,5,4,0,3]) (![4,0,1,5,3,2]) (by decide) (by decide)

private theorem rp236514 : Reached p236514 := rename (Reached.reflect (Reached.transpose (rp346215))) (by decide)

private def p236541 : Perm (Fin 6) := mkPerm (![1,2,5,4,3,0]) (![5,0,1,4,3,2]) (by decide) (by decide)

private def p241356 : Perm (Fin 6) := mkPerm (![1,3,0,2,4,5]) (![2,0,3,1,4,5]) (by decide) (by decide)

private def p241365 : Perm (Fin 6) := mkPerm (![1,3,0,2,5,4]) (![2,0,3,1,5,4]) (by decide) (by decide)

private def p241536 : Perm (Fin 6) := mkPerm (![1,3,0,4,2,5]) (![2,0,4,1,3,5]) (by decide) (by decide)

private def p241563 : Perm (Fin 6) := mkPerm (![1,3,0,4,5,2]) (![2,0,5,1,3,4]) (by decide) (by decide)

private def p316254 : Perm (Fin 6) := mkPerm (![2,0,5,1,4,3]) (![1,3,0,5,4,2]) (by decide) (by decide)

private theorem rp316254 : Reached p316254 := .window ⟨![2,4,5],by decide,by decide⟩ ⟨![(1,0),(0,0),(1,2),(0,2),(2,1),(2,0)],by decide,by decide⟩

private def p241653 : Perm (Fin 6) := mkPerm (![1,3,0,5,4,2]) (![2,0,5,1,4,3]) (by decide) (by decide)

private theorem rp241653 : Reached p241653 := rename (Reached.transpose (rp316254)) (by decide)

private def p243156 : Perm (Fin 6) := mkPerm (![1,3,2,0,4,5]) (![3,0,2,1,4,5]) (by decide) (by decide)

private def p243165 : Perm (Fin 6) := mkPerm (![1,3,2,0,5,4]) (![3,0,2,1,5,4]) (by decide) (by decide)

private def p243516 : Perm (Fin 6) := mkPerm (![1,3,2,4,0,5]) (![4,0,2,1,3,5]) (by decide) (by decide)

private def p243561 : Perm (Fin 6) := mkPerm (![1,3,2,4,5,0]) (![5,0,2,1,3,4]) (by decide) (by decide)

private def p462315 : Perm (Fin 6) := mkPerm (![3,5,1,2,0,4]) (![4,2,3,0,5,1]) (by decide) (by decide)

private theorem rp462315 : Reached p462315 := .spiral (η:=p3412) (by unfold Classes39.Spiral.forbidden; decide) ⟨![0,1,2,3],by decide,by decide⟩ ⟨![(2,1),(2,0),(3,1),(3,2),(4,1),(1,1)],by decide,by decide⟩

private def p243615 : Perm (Fin 6) := mkPerm (![1,3,2,5,0,4]) (![4,0,2,1,5,3]) (by decide) (by decide)

private theorem rp243615 : Reached p243615 := rename (Reached.reflect (Reached.transpose (rp462315))) (by decide)

private def p243651 : Perm (Fin 6) := mkPerm (![1,3,2,5,4,0]) (![5,0,2,1,4,3]) (by decide) (by decide)

private def p245136 : Perm (Fin 6) := mkPerm (![1,3,4,0,2,5]) (![3,0,4,1,2,5]) (by decide) (by decide)

private def p532614 : Perm (Fin 6) := mkPerm (![4,2,1,5,0,3]) (![4,2,1,5,0,3]) (by decide) (by decide)

private theorem rp532614 : Reached p532614 := .tiles ⟨0,1,4,by decide⟩ ⟨fun x => decide (x=(4,0)),![((5,0),0),((4,0),0),((4,0),1),((5,1),0),((4,1),0),((4,2),0)],by decide,by decide⟩

private def p245163 : Perm (Fin 6) := mkPerm (![1,3,4,0,5,2]) (![3,0,5,1,2,4]) (by decide) (by decide)

private theorem rp245163 : Reached p245163 := rename (Reached.reflect (rp532614)) (by decide)

private def p245316 : Perm (Fin 6) := mkPerm (![1,3,4,2,0,5]) (![4,0,3,1,2,5]) (by decide) (by decide)

private def p245361 : Perm (Fin 6) := mkPerm (![1,3,4,2,5,0]) (![5,0,3,1,2,4]) (by decide) (by decide)

private def p245613 : Perm (Fin 6) := mkPerm (![1,3,4,5,0,2]) (![4,0,5,1,2,3]) (by decide) (by decide)

private theorem rp245613 : Reached p245613 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨3,by decide⟩,p213⟩ : Frame 3) (Reached.reflect (rp321))) (by decide)

private def p245631 : Perm (Fin 6) := mkPerm (![1,3,4,5,2,0]) (![5,0,4,1,2,3]) (by decide) (by decide)

private def p246135 : Perm (Fin 6) := mkPerm (![1,3,5,0,2,4]) (![3,0,4,1,5,2]) (by decide) (by decide)

private theorem rp246135 : Reached p246135 := .spiral (η:=p3412) (by unfold Classes39.Spiral.forbidden; decide) ⟨![1,2,3,4],by decide,by decide⟩ ⟨![(3,0),(2,1),(2,0),(0,2),(1,2),(1,1)],by decide,by decide⟩

private def p351642 : Perm (Fin 6) := mkPerm (![2,4,0,5,3,1]) (![2,5,0,4,1,3]) (by decide) (by decide)

private theorem rp351642 : Reached p351642 := .window ⟨![1,4,5],by decide,by decide⟩ ⟨![(1,1),(1,2),(0,2),(3,0),(2,1),(2,0)],by decide,by decide⟩

private def p246153 : Perm (Fin 6) := mkPerm (![1,3,5,0,4,2]) (![3,0,5,1,4,2]) (by decide) (by decide)

private theorem rp246153 : Reached p246153 := rename (Reached.transpose (Reached.reflect (Reached.transpose (rp351642)))) (by decide)

private def p246315 : Perm (Fin 6) := mkPerm (![1,3,5,2,0,4]) (![4,0,3,1,5,2]) (by decide) (by decide)

private theorem rp246315 : Reached p246315 := .window ⟨![1,3,4],by decide,by decide⟩ ⟨![(1,1),(1,2),(3,0),(2,1),(2,0),(2,2)],by decide,by decide⟩

private def p246351 : Perm (Fin 6) := mkPerm (![1,3,5,2,4,0]) (![5,0,3,1,4,2]) (by decide) (by decide)

private def p315642 : Perm (Fin 6) := mkPerm (![2,0,4,5,3,1]) (![1,5,0,4,2,3]) (by decide) (by decide)

private theorem rp315642 : Reached p315642 := .window ⟨![2,4,5],by decide,by decide⟩ ⟨![(1,1),(0,1),(1,2),(3,0),(2,1),(2,0)],by decide,by decide⟩

private def p246513 : Perm (Fin 6) := mkPerm (![1,3,5,4,0,2]) (![4,0,5,1,3,2]) (by decide) (by decide)

private theorem rp246513 : Reached p246513 := rename (Reached.transpose (Reached.reflect (Reached.transpose (rp315642)))) (by decide)

private def p246531 : Perm (Fin 6) := mkPerm (![1,3,5,4,2,0]) (![5,0,4,1,3,2]) (by decide) (by decide)

private def p251346 : Perm (Fin 6) := mkPerm (![1,4,0,2,3,5]) (![2,0,3,4,1,5]) (by decide) (by decide)

private def p251436 : Perm (Fin 6) := mkPerm (![1,4,0,3,2,5]) (![2,0,4,3,1,5]) (by decide) (by decide)

private def p413625 : Perm (Fin 6) := mkPerm (![3,0,2,5,1,4]) (![1,4,2,0,5,3]) (by decide) (by decide)

private theorem rp413625 : Reached p413625 := .window ⟨![0,2,4],by decide,by decide⟩ ⟨![(3,1),(2,2),(4,0),(5,1),(4,1),(4,2)],by decide,by decide⟩

private def p251463 : Perm (Fin 6) := mkPerm (![1,4,0,3,5,2]) (![2,0,5,3,1,4]) (by decide) (by decide)

private theorem rp251463 : Reached p251463 := rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp413625))))) (by decide)

private def p526143 : Perm (Fin 6) := mkPerm (![4,1,5,0,3,2]) (![3,1,5,4,0,2]) (by decide) (by decide)

private theorem rp526143 : Reached p526143 := .tiles ⟨0,1,3,by decide⟩ ⟨fun x => decide (x=(4,2)),![((5,0),0),((4,0),0),((5,1),0),((4,1),0),((4,2),0),((4,2),1)],by decide,by decide⟩

private def p251634 : Perm (Fin 6) := mkPerm (![1,4,0,5,2,3]) (![2,0,4,5,1,3]) (by decide) (by decide)

private theorem rp251634 : Reached p251634 := rename (Reached.reflect (rp526143)) (by decide)

private def p251643 : Perm (Fin 6) := mkPerm (![1,4,0,5,3,2]) (![2,0,5,4,1,3]) (by decide) (by decide)

private theorem rp251643 : Reached p251643 := .window ⟨![1,4,5],by decide,by decide⟩ ⟨![(1,0),(1,2),(0,2),(3,0),(2,1),(2,0)],by decide,by decide⟩

private def p253146 : Perm (Fin 6) := mkPerm (![1,4,2,0,3,5]) (![3,0,2,4,1,5]) (by decide) (by decide)

private def p253164 : Perm (Fin 6) := mkPerm (![1,4,2,0,5,3]) (![3,0,2,5,1,4]) (by decide) (by decide)

private def p253416 : Perm (Fin 6) := mkPerm (![1,4,2,3,0,5]) (![4,0,2,3,1,5]) (by decide) (by decide)

private def p253461 : Perm (Fin 6) := mkPerm (![1,4,2,3,5,0]) (![5,0,2,3,1,4]) (by decide) (by decide)

private def p361425 : Perm (Fin 6) := mkPerm (![2,5,0,3,1,4]) (![2,4,0,3,5,1]) (by decide) (by decide)

private theorem rp361425 : Reached p361425 := .spiral (η:=p3412) (by unfold Classes39.Spiral.forbidden; decide) ⟨![0,1,2,4],by decide,by decide⟩ ⟨![(3,1),(2,2),(4,1),(5,1),(4,0),(5,0)],by decide,by decide⟩

private def p253614 : Perm (Fin 6) := mkPerm (![1,4,2,5,0,3]) (![4,0,2,5,1,3]) (by decide) (by decide)

private theorem rp253614 : Reached p253614 := rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp361425))))) (by decide)

private def p253641 : Perm (Fin 6) := mkPerm (![1,4,2,5,3,0]) (![5,0,2,4,1,3]) (by decide) (by decide)

private def p254136 : Perm (Fin 6) := mkPerm (![1,4,3,0,2,5]) (![3,0,4,2,1,5]) (by decide) (by decide)

private def p416325 : Perm (Fin 6) := mkPerm (![3,0,5,2,1,4]) (![1,4,3,0,5,2]) (by decide) (by decide)

private theorem rp416325 : Reached p416325 := .window ⟨![0,3,4],by decide,by decide⟩ ⟨![(1,2),(0,2),(3,0),(2,1),(2,0),(2,2)],by decide,by decide⟩

private def p254163 : Perm (Fin 6) := mkPerm (![1,4,3,0,5,2]) (![3,0,5,2,1,4]) (by decide) (by decide)

private theorem rp254163 : Reached p254163 := rename (Reached.transpose (rp416325)) (by decide)

private def p254316 : Perm (Fin 6) := mkPerm (![1,4,3,2,0,5]) (![4,0,3,2,1,5]) (by decide) (by decide)

private def p254361 : Perm (Fin 6) := mkPerm (![1,4,3,2,5,0]) (![5,0,3,2,1,4]) (by decide) (by decide)

private def p461325 : Perm (Fin 6) := mkPerm (![3,5,0,2,1,4]) (![2,4,3,0,5,1]) (by decide) (by decide)

private theorem rp461325 : Reached p461325 := .spiral (η:=p3412) (by unfold Classes39.Spiral.forbidden; decide) ⟨![0,1,2,3],by decide,by decide⟩ ⟨![(2,1),(2,0),(3,1),(2,2),(4,2),(1,1)],by decide,by decide⟩

private def p254613 : Perm (Fin 6) := mkPerm (![1,4,3,5,0,2]) (![4,0,5,2,1,3]) (by decide) (by decide)

private theorem rp254613 : Reached p254613 := rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp461325))))) (by decide)

private def p254631 : Perm (Fin 6) := mkPerm (![1,4,3,5,2,0]) (![5,0,4,2,1,3]) (by decide) (by decide)

private def p346125 : Perm (Fin 6) := mkPerm (![2,3,5,0,1,4]) (![3,4,0,1,5,2]) (by decide) (by decide)

private theorem rp346125 : Reached p346125 := .spiral (η:=p3412) (by unfold Classes39.Spiral.forbidden; decide) ⟨![0,1,3,4],by decide,by decide⟩ ⟨![(3,1),(3,2),(2,2),(4,1),(4,0),(5,0)],by decide,by decide⟩

private def p256134 : Perm (Fin 6) := mkPerm (![1,4,5,0,2,3]) (![3,0,4,5,1,2]) (by decide) (by decide)

private theorem rp256134 : Reached p256134 := rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp346125))))) (by decide)

private def p256143 : Perm (Fin 6) := mkPerm (![1,4,5,0,3,2]) (![3,0,5,4,1,2]) (by decide) (by decide)

private theorem rp256143 : Reached p256143 := .window ⟨![1,4,5],by decide,by decide⟩ ⟨![(3,0),(3,1),(3,2),(2,2),(4,0),(4,1)],by decide,by decide⟩

private def p451362 : Perm (Fin 6) := mkPerm (![3,4,0,2,5,1]) (![2,5,3,0,1,4]) (by decide) (by decide)

private theorem rp451362 : Reached p451362 := .window ⟨![0,3,5],by decide,by decide⟩ ⟨![(3,1),(3,2),(2,2),(4,0),(5,1),(4,1)],by decide,by decide⟩

private def p256314 : Perm (Fin 6) := mkPerm (![1,4,5,2,0,3]) (![4,0,3,5,1,2]) (by decide) (by decide)

private theorem rp256314 : Reached p256314 := rename (Reached.reflect (Reached.transpose (Reached.reflect (rp451362)))) (by decide)

private def p256341 : Perm (Fin 6) := mkPerm (![1,4,5,2,3,0]) (![5,0,3,4,1,2]) (by decide) (by decide)

private def p463125 : Perm (Fin 6) := mkPerm (![3,5,2,0,1,4]) (![3,4,2,0,5,1]) (by decide) (by decide)

private theorem rp463125 : Reached p463125 := .spiral (η:=p3412) (by unfold Classes39.Spiral.forbidden; decide) ⟨![0,1,3,4],by decide,by decide⟩ ⟨![(2,1),(2,0),(3,1),(4,1),(4,0),(1,1)],by decide,by decide⟩

private def p256413 : Perm (Fin 6) := mkPerm (![1,4,5,3,0,2]) (![4,0,5,3,1,2]) (by decide) (by decide)

private theorem rp256413 : Reached p256413 := rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp463125))))) (by decide)

private def p256431 : Perm (Fin 6) := mkPerm (![1,4,5,3,2,0]) (![5,0,4,3,1,2]) (by decide) (by decide)

private def p261345 : Perm (Fin 6) := mkPerm (![1,5,0,2,3,4]) (![2,0,3,4,5,1]) (by decide) (by decide)

private def p261354 : Perm (Fin 6) := mkPerm (![1,5,0,2,4,3]) (![2,0,3,5,4,1]) (by decide) (by decide)

private def p261435 : Perm (Fin 6) := mkPerm (![1,5,0,3,2,4]) (![2,0,4,3,5,1]) (by decide) (by decide)

private def p261453 : Perm (Fin 6) := mkPerm (![1,5,0,3,4,2]) (![2,0,5,3,4,1]) (by decide) (by decide)

private def p261534 : Perm (Fin 6) := mkPerm (![1,5,0,4,2,3]) (![2,0,4,5,3,1]) (by decide) (by decide)

private def p261543 : Perm (Fin 6) := mkPerm (![1,5,0,4,3,2]) (![2,0,5,4,3,1]) (by decide) (by decide)

private def p263145 : Perm (Fin 6) := mkPerm (![1,5,2,0,3,4]) (![3,0,2,4,5,1]) (by decide) (by decide)

private def p263154 : Perm (Fin 6) := mkPerm (![1,5,2,0,4,3]) (![3,0,2,5,4,1]) (by decide) (by decide)

private def p263415 : Perm (Fin 6) := mkPerm (![1,5,2,3,0,4]) (![4,0,2,3,5,1]) (by decide) (by decide)

private theorem rp263415 : Reached p263415 := .tiles ⟨1,2,4,by decide⟩ ⟨fun _ => false,![((1,1),0),((3,0),0),((2,1),0),((2,1),1),((2,0),0),((2,2),0)],by decide,by decide⟩

private def p263451 : Perm (Fin 6) := mkPerm (![1,5,2,3,4,0]) (![5,0,2,3,4,1]) (by decide) (by decide)

private def p263514 : Perm (Fin 6) := mkPerm (![1,5,2,4,0,3]) (![4,0,2,5,3,1]) (by decide) (by decide)

private def p263541 : Perm (Fin 6) := mkPerm (![1,5,2,4,3,0]) (![5,0,2,4,3,1]) (by decide) (by decide)

private def p264135 : Perm (Fin 6) := mkPerm (![1,5,3,0,2,4]) (![3,0,4,2,5,1]) (by decide) (by decide)

private def p264153 : Perm (Fin 6) := mkPerm (![1,5,3,0,4,2]) (![3,0,5,2,4,1]) (by decide) (by decide)

private def p264315 : Perm (Fin 6) := mkPerm (![1,5,3,2,0,4]) (![4,0,3,2,5,1]) (by decide) (by decide)

private def p264351 : Perm (Fin 6) := mkPerm (![1,5,3,2,4,0]) (![5,0,3,2,4,1]) (by decide) (by decide)

private def p264513 : Perm (Fin 6) := mkPerm (![1,5,3,4,0,2]) (![4,0,5,2,3,1]) (by decide) (by decide)

private def p264531 : Perm (Fin 6) := mkPerm (![1,5,3,4,2,0]) (![5,0,4,2,3,1]) (by decide) (by decide)

private def p265134 : Perm (Fin 6) := mkPerm (![1,5,4,0,2,3]) (![3,0,4,5,2,1]) (by decide) (by decide)

private def p265143 : Perm (Fin 6) := mkPerm (![1,5,4,0,3,2]) (![3,0,5,4,2,1]) (by decide) (by decide)

private def p265314 : Perm (Fin 6) := mkPerm (![1,5,4,2,0,3]) (![4,0,3,5,2,1]) (by decide) (by decide)

private def p265341 : Perm (Fin 6) := mkPerm (![1,5,4,2,3,0]) (![5,0,3,4,2,1]) (by decide) (by decide)

private def p265413 : Perm (Fin 6) := mkPerm (![1,5,4,3,0,2]) (![4,0,5,3,2,1]) (by decide) (by decide)

private def p265431 : Perm (Fin 6) := mkPerm (![1,5,4,3,2,0]) (![5,0,4,3,2,1]) (by decide) (by decide)

private def p312456 : Perm (Fin 6) := mkPerm (![2,0,1,3,4,5]) (![1,2,0,3,4,5]) (by decide) (by decide)

private def p312465 : Perm (Fin 6) := mkPerm (![2,0,1,3,5,4]) (![1,2,0,3,5,4]) (by decide) (by decide)

private def p312546 : Perm (Fin 6) := mkPerm (![2,0,1,4,3,5]) (![1,2,0,4,3,5]) (by decide) (by decide)

private def p312564 : Perm (Fin 6) := mkPerm (![2,0,1,4,5,3]) (![1,2,0,5,3,4]) (by decide) (by decide)

private def p312645 : Perm (Fin 6) := mkPerm (![2,0,1,5,3,4]) (![1,2,0,4,5,3]) (by decide) (by decide)

private def p312654 : Perm (Fin 6) := mkPerm (![2,0,1,5,4,3]) (![1,2,0,5,4,3]) (by decide) (by decide)

private def p314256 : Perm (Fin 6) := mkPerm (![2,0,3,1,4,5]) (![1,3,0,2,4,5]) (by decide) (by decide)

private def p314265 : Perm (Fin 6) := mkPerm (![2,0,3,1,5,4]) (![1,3,0,2,5,4]) (by decide) (by decide)

private def p314526 : Perm (Fin 6) := mkPerm (![2,0,3,4,1,5]) (![1,4,0,2,3,5]) (by decide) (by decide)

private def p314562 : Perm (Fin 6) := mkPerm (![2,0,3,4,5,1]) (![1,5,0,2,3,4]) (by decide) (by decide)

private def p314652 : Perm (Fin 6) := mkPerm (![2,0,3,5,4,1]) (![1,5,0,2,4,3]) (by decide) (by decide)

private def p315246 : Perm (Fin 6) := mkPerm (![2,0,4,1,3,5]) (![1,3,0,4,2,5]) (by decide) (by decide)

private def p315426 : Perm (Fin 6) := mkPerm (![2,0,4,3,1,5]) (![1,4,0,3,2,5]) (by decide) (by decide)

private def p315462 : Perm (Fin 6) := mkPerm (![2,0,4,3,5,1]) (![1,5,0,3,2,4]) (by decide) (by decide)

private def p315624 : Perm (Fin 6) := mkPerm (![2,0,4,5,1,3]) (![1,4,0,5,2,3]) (by decide) (by decide)

private def p316245 : Perm (Fin 6) := mkPerm (![2,0,5,1,3,4]) (![1,3,0,4,5,2]) (by decide) (by decide)

private def p316425 : Perm (Fin 6) := mkPerm (![2,0,5,3,1,4]) (![1,4,0,3,5,2]) (by decide) (by decide)

private def p316452 : Perm (Fin 6) := mkPerm (![2,0,5,3,4,1]) (![1,5,0,3,4,2]) (by decide) (by decide)

private def p316524 : Perm (Fin 6) := mkPerm (![2,0,5,4,1,3]) (![1,4,0,5,3,2]) (by decide) (by decide)

private def p316542 : Perm (Fin 6) := mkPerm (![2,0,5,4,3,1]) (![1,5,0,4,3,2]) (by decide) (by decide)

private def p321456 : Perm (Fin 6) := mkPerm (![2,1,0,3,4,5]) (![2,1,0,3,4,5]) (by decide) (by decide)

private def p321465 : Perm (Fin 6) := mkPerm (![2,1,0,3,5,4]) (![2,1,0,3,5,4]) (by decide) (by decide)

private def p321546 : Perm (Fin 6) := mkPerm (![2,1,0,4,3,5]) (![2,1,0,4,3,5]) (by decide) (by decide)

private def p321564 : Perm (Fin 6) := mkPerm (![2,1,0,4,5,3]) (![2,1,0,5,3,4]) (by decide) (by decide)

private def p321645 : Perm (Fin 6) := mkPerm (![2,1,0,5,3,4]) (![2,1,0,4,5,3]) (by decide) (by decide)

private def p321654 : Perm (Fin 6) := mkPerm (![2,1,0,5,4,3]) (![2,1,0,5,4,3]) (by decide) (by decide)

private theorem rp321654 : Reached p321654 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p321⟩ : Frame 3) (rp321)) (by decide)

private def p324156 : Perm (Fin 6) := mkPerm (![2,1,3,0,4,5]) (![3,1,0,2,4,5]) (by decide) (by decide)

private def p324165 : Perm (Fin 6) := mkPerm (![2,1,3,0,5,4]) (![3,1,0,2,5,4]) (by decide) (by decide)

private def p324516 : Perm (Fin 6) := mkPerm (![2,1,3,4,0,5]) (![4,1,0,2,3,5]) (by decide) (by decide)

private def p324561 : Perm (Fin 6) := mkPerm (![2,1,3,4,5,0]) (![5,1,0,2,3,4]) (by decide) (by decide)

private def p324615 : Perm (Fin 6) := mkPerm (![2,1,3,5,0,4]) (![4,1,0,2,5,3]) (by decide) (by decide)

private def p324651 : Perm (Fin 6) := mkPerm (![2,1,3,5,4,0]) (![5,1,0,2,4,3]) (by decide) (by decide)

private def p325146 : Perm (Fin 6) := mkPerm (![2,1,4,0,3,5]) (![3,1,0,4,2,5]) (by decide) (by decide)

private def p325164 : Perm (Fin 6) := mkPerm (![2,1,4,0,5,3]) (![3,1,0,5,2,4]) (by decide) (by decide)

private def p325416 : Perm (Fin 6) := mkPerm (![2,1,4,3,0,5]) (![4,1,0,3,2,5]) (by decide) (by decide)

private def p325461 : Perm (Fin 6) := mkPerm (![2,1,4,3,5,0]) (![5,1,0,3,2,4]) (by decide) (by decide)

private def p325614 : Perm (Fin 6) := mkPerm (![2,1,4,5,0,3]) (![4,1,0,5,2,3]) (by decide) (by decide)

private def p325641 : Perm (Fin 6) := mkPerm (![2,1,4,5,3,0]) (![5,1,0,4,2,3]) (by decide) (by decide)

private def p326145 : Perm (Fin 6) := mkPerm (![2,1,5,0,3,4]) (![3,1,0,4,5,2]) (by decide) (by decide)

private def p326415 : Perm (Fin 6) := mkPerm (![2,1,5,3,0,4]) (![4,1,0,3,5,2]) (by decide) (by decide)

private def p326451 : Perm (Fin 6) := mkPerm (![2,1,5,3,4,0]) (![5,1,0,3,4,2]) (by decide) (by decide)

private def p326514 : Perm (Fin 6) := mkPerm (![2,1,5,4,0,3]) (![4,1,0,5,3,2]) (by decide) (by decide)

private def p326541 : Perm (Fin 6) := mkPerm (![2,1,5,4,3,0]) (![5,1,0,4,3,2]) (by decide) (by decide)

private def p341256 : Perm (Fin 6) := mkPerm (![2,3,0,1,4,5]) (![2,3,0,1,4,5]) (by decide) (by decide)

private def p341265 : Perm (Fin 6) := mkPerm (![2,3,0,1,5,4]) (![2,3,0,1,5,4]) (by decide) (by decide)

private def p341526 : Perm (Fin 6) := mkPerm (![2,3,0,4,1,5]) (![2,4,0,1,3,5]) (by decide) (by decide)

private def p341562 : Perm (Fin 6) := mkPerm (![2,3,0,4,5,1]) (![2,5,0,1,3,4]) (by decide) (by decide)

private def p341625 : Perm (Fin 6) := mkPerm (![2,3,0,5,1,4]) (![2,4,0,1,5,3]) (by decide) (by decide)

private def p341652 : Perm (Fin 6) := mkPerm (![2,3,0,5,4,1]) (![2,5,0,1,4,3]) (by decide) (by decide)

private def p342156 : Perm (Fin 6) := mkPerm (![2,3,1,0,4,5]) (![3,2,0,1,4,5]) (by decide) (by decide)

private def p342165 : Perm (Fin 6) := mkPerm (![2,3,1,0,5,4]) (![3,2,0,1,5,4]) (by decide) (by decide)

private def p342516 : Perm (Fin 6) := mkPerm (![2,3,1,4,0,5]) (![4,2,0,1,3,5]) (by decide) (by decide)

private def p342561 : Perm (Fin 6) := mkPerm (![2,3,1,4,5,0]) (![5,2,0,1,3,4]) (by decide) (by decide)

private def p342615 : Perm (Fin 6) := mkPerm (![2,3,1,5,0,4]) (![4,2,0,1,5,3]) (by decide) (by decide)

private def p342651 : Perm (Fin 6) := mkPerm (![2,3,1,5,4,0]) (![5,2,0,1,4,3]) (by decide) (by decide)

private def p345126 : Perm (Fin 6) := mkPerm (![2,3,4,0,1,5]) (![3,4,0,1,2,5]) (by decide) (by decide)

private def p345162 : Perm (Fin 6) := mkPerm (![2,3,4,0,5,1]) (![3,5,0,1,2,4]) (by decide) (by decide)

private def p345216 : Perm (Fin 6) := mkPerm (![2,3,4,1,0,5]) (![4,3,0,1,2,5]) (by decide) (by decide)

private def p345261 : Perm (Fin 6) := mkPerm (![2,3,4,1,5,0]) (![5,3,0,1,2,4]) (by decide) (by decide)

private def p345612 : Perm (Fin 6) := mkPerm (![2,3,4,5,0,1]) (![4,5,0,1,2,3]) (by decide) (by decide)

private def p345621 : Perm (Fin 6) := mkPerm (![2,3,4,5,1,0]) (![5,4,0,1,2,3]) (by decide) (by decide)

private def p346152 : Perm (Fin 6) := mkPerm (![2,3,5,0,4,1]) (![3,5,0,1,4,2]) (by decide) (by decide)

private def p346251 : Perm (Fin 6) := mkPerm (![2,3,5,1,4,0]) (![5,3,0,1,4,2]) (by decide) (by decide)

private def p346512 : Perm (Fin 6) := mkPerm (![2,3,5,4,0,1]) (![4,5,0,1,3,2]) (by decide) (by decide)

private def p346521 : Perm (Fin 6) := mkPerm (![2,3,5,4,1,0]) (![5,4,0,1,3,2]) (by decide) (by decide)

private def p351246 : Perm (Fin 6) := mkPerm (![2,4,0,1,3,5]) (![2,3,0,4,1,5]) (by decide) (by decide)

private def p351264 : Perm (Fin 6) := mkPerm (![2,4,0,1,5,3]) (![2,3,0,5,1,4]) (by decide) (by decide)

private def p351426 : Perm (Fin 6) := mkPerm (![2,4,0,3,1,5]) (![2,4,0,3,1,5]) (by decide) (by decide)

private def p351462 : Perm (Fin 6) := mkPerm (![2,4,0,3,5,1]) (![2,5,0,3,1,4]) (by decide) (by decide)

private def p352146 : Perm (Fin 6) := mkPerm (![2,4,1,0,3,5]) (![3,2,0,4,1,5]) (by decide) (by decide)

private def p352164 : Perm (Fin 6) := mkPerm (![2,4,1,0,5,3]) (![3,2,0,5,1,4]) (by decide) (by decide)

private def p352416 : Perm (Fin 6) := mkPerm (![2,4,1,3,0,5]) (![4,2,0,3,1,5]) (by decide) (by decide)

private def p352461 : Perm (Fin 6) := mkPerm (![2,4,1,3,5,0]) (![5,2,0,3,1,4]) (by decide) (by decide)

private def p352614 : Perm (Fin 6) := mkPerm (![2,4,1,5,0,3]) (![4,2,0,5,1,3]) (by decide) (by decide)

private def p352641 : Perm (Fin 6) := mkPerm (![2,4,1,5,3,0]) (![5,2,0,4,1,3]) (by decide) (by decide)

private def p354126 : Perm (Fin 6) := mkPerm (![2,4,3,0,1,5]) (![3,4,0,2,1,5]) (by decide) (by decide)

private def p354162 : Perm (Fin 6) := mkPerm (![2,4,3,0,5,1]) (![3,5,0,2,1,4]) (by decide) (by decide)

private def p354216 : Perm (Fin 6) := mkPerm (![2,4,3,1,0,5]) (![4,3,0,2,1,5]) (by decide) (by decide)

private def p354261 : Perm (Fin 6) := mkPerm (![2,4,3,1,5,0]) (![5,3,0,2,1,4]) (by decide) (by decide)

private def p354612 : Perm (Fin 6) := mkPerm (![2,4,3,5,0,1]) (![4,5,0,2,1,3]) (by decide) (by decide)

private def p354621 : Perm (Fin 6) := mkPerm (![2,4,3,5,1,0]) (![5,4,0,2,1,3]) (by decide) (by decide)

private def p356142 : Perm (Fin 6) := mkPerm (![2,4,5,0,3,1]) (![3,5,0,4,1,2]) (by decide) (by decide)

private def p356214 : Perm (Fin 6) := mkPerm (![2,4,5,1,0,3]) (![4,3,0,5,1,2]) (by decide) (by decide)

private def p356241 : Perm (Fin 6) := mkPerm (![2,4,5,1,3,0]) (![5,3,0,4,1,2]) (by decide) (by decide)

private def p356412 : Perm (Fin 6) := mkPerm (![2,4,5,3,0,1]) (![4,5,0,3,1,2]) (by decide) (by decide)

private def p356421 : Perm (Fin 6) := mkPerm (![2,4,5,3,1,0]) (![5,4,0,3,1,2]) (by decide) (by decide)

private def p361245 : Perm (Fin 6) := mkPerm (![2,5,0,1,3,4]) (![2,3,0,4,5,1]) (by decide) (by decide)

private def p361254 : Perm (Fin 6) := mkPerm (![2,5,0,1,4,3]) (![2,3,0,5,4,1]) (by decide) (by decide)

private def p361452 : Perm (Fin 6) := mkPerm (![2,5,0,3,4,1]) (![2,5,0,3,4,1]) (by decide) (by decide)

private def p361524 : Perm (Fin 6) := mkPerm (![2,5,0,4,1,3]) (![2,4,0,5,3,1]) (by decide) (by decide)

private def p361542 : Perm (Fin 6) := mkPerm (![2,5,0,4,3,1]) (![2,5,0,4,3,1]) (by decide) (by decide)

private def p362145 : Perm (Fin 6) := mkPerm (![2,5,1,0,3,4]) (![3,2,0,4,5,1]) (by decide) (by decide)

private def p362154 : Perm (Fin 6) := mkPerm (![2,5,1,0,4,3]) (![3,2,0,5,4,1]) (by decide) (by decide)

private def p362415 : Perm (Fin 6) := mkPerm (![2,5,1,3,0,4]) (![4,2,0,3,5,1]) (by decide) (by decide)

private def p362451 : Perm (Fin 6) := mkPerm (![2,5,1,3,4,0]) (![5,2,0,3,4,1]) (by decide) (by decide)

private def p362514 : Perm (Fin 6) := mkPerm (![2,5,1,4,0,3]) (![4,2,0,5,3,1]) (by decide) (by decide)

private def p362541 : Perm (Fin 6) := mkPerm (![2,5,1,4,3,0]) (![5,2,0,4,3,1]) (by decide) (by decide)

private def p364125 : Perm (Fin 6) := mkPerm (![2,5,3,0,1,4]) (![3,4,0,2,5,1]) (by decide) (by decide)

private def p364152 : Perm (Fin 6) := mkPerm (![2,5,3,0,4,1]) (![3,5,0,2,4,1]) (by decide) (by decide)

private def p364215 : Perm (Fin 6) := mkPerm (![2,5,3,1,0,4]) (![4,3,0,2,5,1]) (by decide) (by decide)

private def p364251 : Perm (Fin 6) := mkPerm (![2,5,3,1,4,0]) (![5,3,0,2,4,1]) (by decide) (by decide)

private def p364512 : Perm (Fin 6) := mkPerm (![2,5,3,4,0,1]) (![4,5,0,2,3,1]) (by decide) (by decide)

private def p364521 : Perm (Fin 6) := mkPerm (![2,5,3,4,1,0]) (![5,4,0,2,3,1]) (by decide) (by decide)

private def p365124 : Perm (Fin 6) := mkPerm (![2,5,4,0,1,3]) (![3,4,0,5,2,1]) (by decide) (by decide)

private def p365142 : Perm (Fin 6) := mkPerm (![2,5,4,0,3,1]) (![3,5,0,4,2,1]) (by decide) (by decide)

private def p365214 : Perm (Fin 6) := mkPerm (![2,5,4,1,0,3]) (![4,3,0,5,2,1]) (by decide) (by decide)

private def p365241 : Perm (Fin 6) := mkPerm (![2,5,4,1,3,0]) (![5,3,0,4,2,1]) (by decide) (by decide)

private def p365412 : Perm (Fin 6) := mkPerm (![2,5,4,3,0,1]) (![4,5,0,3,2,1]) (by decide) (by decide)

private def p365421 : Perm (Fin 6) := mkPerm (![2,5,4,3,1,0]) (![5,4,0,3,2,1]) (by decide) (by decide)

private def p412356 : Perm (Fin 6) := mkPerm (![3,0,1,2,4,5]) (![1,2,3,0,4,5]) (by decide) (by decide)

private def p412365 : Perm (Fin 6) := mkPerm (![3,0,1,2,5,4]) (![1,2,3,0,5,4]) (by decide) (by decide)

private def p412536 : Perm (Fin 6) := mkPerm (![3,0,1,4,2,5]) (![1,2,4,0,3,5]) (by decide) (by decide)

private def p412563 : Perm (Fin 6) := mkPerm (![3,0,1,4,5,2]) (![1,2,5,0,3,4]) (by decide) (by decide)

private def p412635 : Perm (Fin 6) := mkPerm (![3,0,1,5,2,4]) (![1,2,4,0,5,3]) (by decide) (by decide)

private def p413256 : Perm (Fin 6) := mkPerm (![3,0,2,1,4,5]) (![1,3,2,0,4,5]) (by decide) (by decide)

private def p413265 : Perm (Fin 6) := mkPerm (![3,0,2,1,5,4]) (![1,3,2,0,5,4]) (by decide) (by decide)

private def p413526 : Perm (Fin 6) := mkPerm (![3,0,2,4,1,5]) (![1,4,2,0,3,5]) (by decide) (by decide)

private def p413562 : Perm (Fin 6) := mkPerm (![3,0,2,4,5,1]) (![1,5,2,0,3,4]) (by decide) (by decide)

private def p413652 : Perm (Fin 6) := mkPerm (![3,0,2,5,4,1]) (![1,5,2,0,4,3]) (by decide) (by decide)

private def p415236 : Perm (Fin 6) := mkPerm (![3,0,4,1,2,5]) (![1,3,4,0,2,5]) (by decide) (by decide)

private def p415263 : Perm (Fin 6) := mkPerm (![3,0,4,1,5,2]) (![1,3,5,0,2,4]) (by decide) (by decide)

private def p415326 : Perm (Fin 6) := mkPerm (![3,0,4,2,1,5]) (![1,4,3,0,2,5]) (by decide) (by decide)

private def p415362 : Perm (Fin 6) := mkPerm (![3,0,4,2,5,1]) (![1,5,3,0,2,4]) (by decide) (by decide)

private def p415623 : Perm (Fin 6) := mkPerm (![3,0,4,5,1,2]) (![1,4,5,0,2,3]) (by decide) (by decide)

private def p415632 : Perm (Fin 6) := mkPerm (![3,0,4,5,2,1]) (![1,5,4,0,2,3]) (by decide) (by decide)

private def p416235 : Perm (Fin 6) := mkPerm (![3,0,5,1,2,4]) (![1,3,4,0,5,2]) (by decide) (by decide)

private def p416253 : Perm (Fin 6) := mkPerm (![3,0,5,1,4,2]) (![1,3,5,0,4,2]) (by decide) (by decide)

private def p416352 : Perm (Fin 6) := mkPerm (![3,0,5,2,4,1]) (![1,5,3,0,4,2]) (by decide) (by decide)

private def p416523 : Perm (Fin 6) := mkPerm (![3,0,5,4,1,2]) (![1,4,5,0,3,2]) (by decide) (by decide)

private def p416532 : Perm (Fin 6) := mkPerm (![3,0,5,4,2,1]) (![1,5,4,0,3,2]) (by decide) (by decide)

private def p421356 : Perm (Fin 6) := mkPerm (![3,1,0,2,4,5]) (![2,1,3,0,4,5]) (by decide) (by decide)

private def p421365 : Perm (Fin 6) := mkPerm (![3,1,0,2,5,4]) (![2,1,3,0,5,4]) (by decide) (by decide)

private def p421536 : Perm (Fin 6) := mkPerm (![3,1,0,4,2,5]) (![2,1,4,0,3,5]) (by decide) (by decide)

private def p421563 : Perm (Fin 6) := mkPerm (![3,1,0,4,5,2]) (![2,1,5,0,3,4]) (by decide) (by decide)

private def p421635 : Perm (Fin 6) := mkPerm (![3,1,0,5,2,4]) (![2,1,4,0,5,3]) (by decide) (by decide)

private def p423156 : Perm (Fin 6) := mkPerm (![3,1,2,0,4,5]) (![3,1,2,0,4,5]) (by decide) (by decide)

private def p423165 : Perm (Fin 6) := mkPerm (![3,1,2,0,5,4]) (![3,1,2,0,5,4]) (by decide) (by decide)

private def p423516 : Perm (Fin 6) := mkPerm (![3,1,2,4,0,5]) (![4,1,2,0,3,5]) (by decide) (by decide)

private def p423561 : Perm (Fin 6) := mkPerm (![3,1,2,4,5,0]) (![5,1,2,0,3,4]) (by decide) (by decide)

private def p423615 : Perm (Fin 6) := mkPerm (![3,1,2,5,0,4]) (![4,1,2,0,5,3]) (by decide) (by decide)

private def p423651 : Perm (Fin 6) := mkPerm (![3,1,2,5,4,0]) (![5,1,2,0,4,3]) (by decide) (by decide)

private def p425136 : Perm (Fin 6) := mkPerm (![3,1,4,0,2,5]) (![3,1,4,0,2,5]) (by decide) (by decide)

private def p425163 : Perm (Fin 6) := mkPerm (![3,1,4,0,5,2]) (![3,1,5,0,2,4]) (by decide) (by decide)

private def p425316 : Perm (Fin 6) := mkPerm (![3,1,4,2,0,5]) (![4,1,3,0,2,5]) (by decide) (by decide)

private def p425361 : Perm (Fin 6) := mkPerm (![3,1,4,2,5,0]) (![5,1,3,0,2,4]) (by decide) (by decide)

private def p425613 : Perm (Fin 6) := mkPerm (![3,1,4,5,0,2]) (![4,1,5,0,2,3]) (by decide) (by decide)

private def p425631 : Perm (Fin 6) := mkPerm (![3,1,4,5,2,0]) (![5,1,4,0,2,3]) (by decide) (by decide)

private def p426135 : Perm (Fin 6) := mkPerm (![3,1,5,0,2,4]) (![3,1,4,0,5,2]) (by decide) (by decide)

private def p426315 : Perm (Fin 6) := mkPerm (![3,1,5,2,0,4]) (![4,1,3,0,5,2]) (by decide) (by decide)

private def p426351 : Perm (Fin 6) := mkPerm (![3,1,5,2,4,0]) (![5,1,3,0,4,2]) (by decide) (by decide)

private def p426513 : Perm (Fin 6) := mkPerm (![3,1,5,4,0,2]) (![4,1,5,0,3,2]) (by decide) (by decide)

private def p426531 : Perm (Fin 6) := mkPerm (![3,1,5,4,2,0]) (![5,1,4,0,3,2]) (by decide) (by decide)

private def p431256 : Perm (Fin 6) := mkPerm (![3,2,0,1,4,5]) (![2,3,1,0,4,5]) (by decide) (by decide)

private def p431265 : Perm (Fin 6) := mkPerm (![3,2,0,1,5,4]) (![2,3,1,0,5,4]) (by decide) (by decide)

private def p431526 : Perm (Fin 6) := mkPerm (![3,2,0,4,1,5]) (![2,4,1,0,3,5]) (by decide) (by decide)

private def p431562 : Perm (Fin 6) := mkPerm (![3,2,0,4,5,1]) (![2,5,1,0,3,4]) (by decide) (by decide)

private def p431625 : Perm (Fin 6) := mkPerm (![3,2,0,5,1,4]) (![2,4,1,0,5,3]) (by decide) (by decide)

private def p431652 : Perm (Fin 6) := mkPerm (![3,2,0,5,4,1]) (![2,5,1,0,4,3]) (by decide) (by decide)

private def p432156 : Perm (Fin 6) := mkPerm (![3,2,1,0,4,5]) (![3,2,1,0,4,5]) (by decide) (by decide)

private def p432165 : Perm (Fin 6) := mkPerm (![3,2,1,0,5,4]) (![3,2,1,0,5,4]) (by decide) (by decide)

private def p432516 : Perm (Fin 6) := mkPerm (![3,2,1,4,0,5]) (![4,2,1,0,3,5]) (by decide) (by decide)

private def p432561 : Perm (Fin 6) := mkPerm (![3,2,1,4,5,0]) (![5,2,1,0,3,4]) (by decide) (by decide)

private def p432615 : Perm (Fin 6) := mkPerm (![3,2,1,5,0,4]) (![4,2,1,0,5,3]) (by decide) (by decide)

private def p432651 : Perm (Fin 6) := mkPerm (![3,2,1,5,4,0]) (![5,2,1,0,4,3]) (by decide) (by decide)

private def p435126 : Perm (Fin 6) := mkPerm (![3,2,4,0,1,5]) (![3,4,1,0,2,5]) (by decide) (by decide)

private def p435162 : Perm (Fin 6) := mkPerm (![3,2,4,0,5,1]) (![3,5,1,0,2,4]) (by decide) (by decide)

private def p435216 : Perm (Fin 6) := mkPerm (![3,2,4,1,0,5]) (![4,3,1,0,2,5]) (by decide) (by decide)

private def p435261 : Perm (Fin 6) := mkPerm (![3,2,4,1,5,0]) (![5,3,1,0,2,4]) (by decide) (by decide)

private def p435612 : Perm (Fin 6) := mkPerm (![3,2,4,5,0,1]) (![4,5,1,0,2,3]) (by decide) (by decide)

private def p435621 : Perm (Fin 6) := mkPerm (![3,2,4,5,1,0]) (![5,4,1,0,2,3]) (by decide) (by decide)

private def p436125 : Perm (Fin 6) := mkPerm (![3,2,5,0,1,4]) (![3,4,1,0,5,2]) (by decide) (by decide)

private def p436152 : Perm (Fin 6) := mkPerm (![3,2,5,0,4,1]) (![3,5,1,0,4,2]) (by decide) (by decide)

private def p436215 : Perm (Fin 6) := mkPerm (![3,2,5,1,0,4]) (![4,3,1,0,5,2]) (by decide) (by decide)

private def p436251 : Perm (Fin 6) := mkPerm (![3,2,5,1,4,0]) (![5,3,1,0,4,2]) (by decide) (by decide)

private def p436512 : Perm (Fin 6) := mkPerm (![3,2,5,4,0,1]) (![4,5,1,0,3,2]) (by decide) (by decide)

private def p436521 : Perm (Fin 6) := mkPerm (![3,2,5,4,1,0]) (![5,4,1,0,3,2]) (by decide) (by decide)

private def p451236 : Perm (Fin 6) := mkPerm (![3,4,0,1,2,5]) (![2,3,4,0,1,5]) (by decide) (by decide)

private def p451263 : Perm (Fin 6) := mkPerm (![3,4,0,1,5,2]) (![2,3,5,0,1,4]) (by decide) (by decide)

private def p451326 : Perm (Fin 6) := mkPerm (![3,4,0,2,1,5]) (![2,4,3,0,1,5]) (by decide) (by decide)

private def p451632 : Perm (Fin 6) := mkPerm (![3,4,0,5,2,1]) (![2,5,4,0,1,3]) (by decide) (by decide)

private def p452136 : Perm (Fin 6) := mkPerm (![3,4,1,0,2,5]) (![3,2,4,0,1,5]) (by decide) (by decide)

private def p452163 : Perm (Fin 6) := mkPerm (![3,4,1,0,5,2]) (![3,2,5,0,1,4]) (by decide) (by decide)

private def p452316 : Perm (Fin 6) := mkPerm (![3,4,1,2,0,5]) (![4,2,3,0,1,5]) (by decide) (by decide)

private def p452361 : Perm (Fin 6) := mkPerm (![3,4,1,2,5,0]) (![5,2,3,0,1,4]) (by decide) (by decide)

private def p452613 : Perm (Fin 6) := mkPerm (![3,4,1,5,0,2]) (![4,2,5,0,1,3]) (by decide) (by decide)

private def p452631 : Perm (Fin 6) := mkPerm (![3,4,1,5,2,0]) (![5,2,4,0,1,3]) (by decide) (by decide)

private def p453126 : Perm (Fin 6) := mkPerm (![3,4,2,0,1,5]) (![3,4,2,0,1,5]) (by decide) (by decide)

private def p453162 : Perm (Fin 6) := mkPerm (![3,4,2,0,5,1]) (![3,5,2,0,1,4]) (by decide) (by decide)

private def p453216 : Perm (Fin 6) := mkPerm (![3,4,2,1,0,5]) (![4,3,2,0,1,5]) (by decide) (by decide)

private def p453261 : Perm (Fin 6) := mkPerm (![3,4,2,1,5,0]) (![5,3,2,0,1,4]) (by decide) (by decide)

private def p453612 : Perm (Fin 6) := mkPerm (![3,4,2,5,0,1]) (![4,5,2,0,1,3]) (by decide) (by decide)

private def p453621 : Perm (Fin 6) := mkPerm (![3,4,2,5,1,0]) (![5,4,2,0,1,3]) (by decide) (by decide)

private def p456123 : Perm (Fin 6) := mkPerm (![3,4,5,0,1,2]) (![3,4,5,0,1,2]) (by decide) (by decide)

private def p456132 : Perm (Fin 6) := mkPerm (![3,4,5,0,2,1]) (![3,5,4,0,1,2]) (by decide) (by decide)

private def p456213 : Perm (Fin 6) := mkPerm (![3,4,5,1,0,2]) (![4,3,5,0,1,2]) (by decide) (by decide)

private def p456231 : Perm (Fin 6) := mkPerm (![3,4,5,1,2,0]) (![5,3,4,0,1,2]) (by decide) (by decide)

private def p456312 : Perm (Fin 6) := mkPerm (![3,4,5,2,0,1]) (![4,5,3,0,1,2]) (by decide) (by decide)

private def p456321 : Perm (Fin 6) := mkPerm (![3,4,5,2,1,0]) (![5,4,3,0,1,2]) (by decide) (by decide)

private def p461235 : Perm (Fin 6) := mkPerm (![3,5,0,1,2,4]) (![2,3,4,0,5,1]) (by decide) (by decide)

private def p461253 : Perm (Fin 6) := mkPerm (![3,5,0,1,4,2]) (![2,3,5,0,4,1]) (by decide) (by decide)

private def p461352 : Perm (Fin 6) := mkPerm (![3,5,0,2,4,1]) (![2,5,3,0,4,1]) (by decide) (by decide)

private def p461523 : Perm (Fin 6) := mkPerm (![3,5,0,4,1,2]) (![2,4,5,0,3,1]) (by decide) (by decide)

private def p461532 : Perm (Fin 6) := mkPerm (![3,5,0,4,2,1]) (![2,5,4,0,3,1]) (by decide) (by decide)

private def p462135 : Perm (Fin 6) := mkPerm (![3,5,1,0,2,4]) (![3,2,4,0,5,1]) (by decide) (by decide)

private def p462153 : Perm (Fin 6) := mkPerm (![3,5,1,0,4,2]) (![3,2,5,0,4,1]) (by decide) (by decide)

private def p462351 : Perm (Fin 6) := mkPerm (![3,5,1,2,4,0]) (![5,2,3,0,4,1]) (by decide) (by decide)

private def p462531 : Perm (Fin 6) := mkPerm (![3,5,1,4,2,0]) (![5,2,4,0,3,1]) (by decide) (by decide)

private def p463215 : Perm (Fin 6) := mkPerm (![3,5,2,1,0,4]) (![4,3,2,0,5,1]) (by decide) (by decide)

private def p463251 : Perm (Fin 6) := mkPerm (![3,5,2,1,4,0]) (![5,3,2,0,4,1]) (by decide) (by decide)

private def p463512 : Perm (Fin 6) := mkPerm (![3,5,2,4,0,1]) (![4,5,2,0,3,1]) (by decide) (by decide)

private def p463521 : Perm (Fin 6) := mkPerm (![3,5,2,4,1,0]) (![5,4,2,0,3,1]) (by decide) (by decide)

private def p465123 : Perm (Fin 6) := mkPerm (![3,5,4,0,1,2]) (![3,4,5,0,2,1]) (by decide) (by decide)

private def p465132 : Perm (Fin 6) := mkPerm (![3,5,4,0,2,1]) (![3,5,4,0,2,1]) (by decide) (by decide)

private def p465213 : Perm (Fin 6) := mkPerm (![3,5,4,1,0,2]) (![4,3,5,0,2,1]) (by decide) (by decide)

private def p465231 : Perm (Fin 6) := mkPerm (![3,5,4,1,2,0]) (![5,3,4,0,2,1]) (by decide) (by decide)

private def p465312 : Perm (Fin 6) := mkPerm (![3,5,4,2,0,1]) (![4,5,3,0,2,1]) (by decide) (by decide)

private def p465321 : Perm (Fin 6) := mkPerm (![3,5,4,2,1,0]) (![5,4,3,0,2,1]) (by decide) (by decide)

private def p512346 : Perm (Fin 6) := mkPerm (![4,0,1,2,3,5]) (![1,2,3,4,0,5]) (by decide) (by decide)

private def p512364 : Perm (Fin 6) := mkPerm (![4,0,1,2,5,3]) (![1,2,3,5,0,4]) (by decide) (by decide)

private def p512436 : Perm (Fin 6) := mkPerm (![4,0,1,3,2,5]) (![1,2,4,3,0,5]) (by decide) (by decide)

private def p512463 : Perm (Fin 6) := mkPerm (![4,0,1,3,5,2]) (![1,2,5,3,0,4]) (by decide) (by decide)

private def p512634 : Perm (Fin 6) := mkPerm (![4,0,1,5,2,3]) (![1,2,4,5,0,3]) (by decide) (by decide)

private def p512643 : Perm (Fin 6) := mkPerm (![4,0,1,5,3,2]) (![1,2,5,4,0,3]) (by decide) (by decide)

private def p513246 : Perm (Fin 6) := mkPerm (![4,0,2,1,3,5]) (![1,3,2,4,0,5]) (by decide) (by decide)

private def p513264 : Perm (Fin 6) := mkPerm (![4,0,2,1,5,3]) (![1,3,2,5,0,4]) (by decide) (by decide)

private def p513426 : Perm (Fin 6) := mkPerm (![4,0,2,3,1,5]) (![1,4,2,3,0,5]) (by decide) (by decide)

private def p513462 : Perm (Fin 6) := mkPerm (![4,0,2,3,5,1]) (![1,5,2,3,0,4]) (by decide) (by decide)

private def p513624 : Perm (Fin 6) := mkPerm (![4,0,2,5,1,3]) (![1,4,2,5,0,3]) (by decide) (by decide)

private def p513642 : Perm (Fin 6) := mkPerm (![4,0,2,5,3,1]) (![1,5,2,4,0,3]) (by decide) (by decide)

private def p514236 : Perm (Fin 6) := mkPerm (![4,0,3,1,2,5]) (![1,3,4,2,0,5]) (by decide) (by decide)

private def p514263 : Perm (Fin 6) := mkPerm (![4,0,3,1,5,2]) (![1,3,5,2,0,4]) (by decide) (by decide)

private def p514326 : Perm (Fin 6) := mkPerm (![4,0,3,2,1,5]) (![1,4,3,2,0,5]) (by decide) (by decide)

private def p514362 : Perm (Fin 6) := mkPerm (![4,0,3,2,5,1]) (![1,5,3,2,0,4]) (by decide) (by decide)

private def p514623 : Perm (Fin 6) := mkPerm (![4,0,3,5,1,2]) (![1,4,5,2,0,3]) (by decide) (by decide)

private def p514632 : Perm (Fin 6) := mkPerm (![4,0,3,5,2,1]) (![1,5,4,2,0,3]) (by decide) (by decide)

private def p516234 : Perm (Fin 6) := mkPerm (![4,0,5,1,2,3]) (![1,3,4,5,0,2]) (by decide) (by decide)

private def p516243 : Perm (Fin 6) := mkPerm (![4,0,5,1,3,2]) (![1,3,5,4,0,2]) (by decide) (by decide)

private def p516324 : Perm (Fin 6) := mkPerm (![4,0,5,2,1,3]) (![1,4,3,5,0,2]) (by decide) (by decide)

private def p516342 : Perm (Fin 6) := mkPerm (![4,0,5,2,3,1]) (![1,5,3,4,0,2]) (by decide) (by decide)

private def p516423 : Perm (Fin 6) := mkPerm (![4,0,5,3,1,2]) (![1,4,5,3,0,2]) (by decide) (by decide)

private def p516432 : Perm (Fin 6) := mkPerm (![4,0,5,3,2,1]) (![1,5,4,3,0,2]) (by decide) (by decide)

private def p521346 : Perm (Fin 6) := mkPerm (![4,1,0,2,3,5]) (![2,1,3,4,0,5]) (by decide) (by decide)

private def p521364 : Perm (Fin 6) := mkPerm (![4,1,0,2,5,3]) (![2,1,3,5,0,4]) (by decide) (by decide)

private def p521436 : Perm (Fin 6) := mkPerm (![4,1,0,3,2,5]) (![2,1,4,3,0,5]) (by decide) (by decide)

private def p521463 : Perm (Fin 6) := mkPerm (![4,1,0,3,5,2]) (![2,1,5,3,0,4]) (by decide) (by decide)

private def p521634 : Perm (Fin 6) := mkPerm (![4,1,0,5,2,3]) (![2,1,4,5,0,3]) (by decide) (by decide)

private def p521643 : Perm (Fin 6) := mkPerm (![4,1,0,5,3,2]) (![2,1,5,4,0,3]) (by decide) (by decide)

private def p523146 : Perm (Fin 6) := mkPerm (![4,1,2,0,3,5]) (![3,1,2,4,0,5]) (by decide) (by decide)

private def p523164 : Perm (Fin 6) := mkPerm (![4,1,2,0,5,3]) (![3,1,2,5,0,4]) (by decide) (by decide)

private def p523416 : Perm (Fin 6) := mkPerm (![4,1,2,3,0,5]) (![4,1,2,3,0,5]) (by decide) (by decide)

private def p523461 : Perm (Fin 6) := mkPerm (![4,1,2,3,5,0]) (![5,1,2,3,0,4]) (by decide) (by decide)

private def p523614 : Perm (Fin 6) := mkPerm (![4,1,2,5,0,3]) (![4,1,2,5,0,3]) (by decide) (by decide)

private def p523641 : Perm (Fin 6) := mkPerm (![4,1,2,5,3,0]) (![5,1,2,4,0,3]) (by decide) (by decide)

private def p524136 : Perm (Fin 6) := mkPerm (![4,1,3,0,2,5]) (![3,1,4,2,0,5]) (by decide) (by decide)

private def p524163 : Perm (Fin 6) := mkPerm (![4,1,3,0,5,2]) (![3,1,5,2,0,4]) (by decide) (by decide)

private def p524316 : Perm (Fin 6) := mkPerm (![4,1,3,2,0,5]) (![4,1,3,2,0,5]) (by decide) (by decide)

private def p524361 : Perm (Fin 6) := mkPerm (![4,1,3,2,5,0]) (![5,1,3,2,0,4]) (by decide) (by decide)

private def p524613 : Perm (Fin 6) := mkPerm (![4,1,3,5,0,2]) (![4,1,5,2,0,3]) (by decide) (by decide)

private def p524631 : Perm (Fin 6) := mkPerm (![4,1,3,5,2,0]) (![5,1,4,2,0,3]) (by decide) (by decide)

private def p526134 : Perm (Fin 6) := mkPerm (![4,1,5,0,2,3]) (![3,1,4,5,0,2]) (by decide) (by decide)

private def p526314 : Perm (Fin 6) := mkPerm (![4,1,5,2,0,3]) (![4,1,3,5,0,2]) (by decide) (by decide)

private def p526341 : Perm (Fin 6) := mkPerm (![4,1,5,2,3,0]) (![5,1,3,4,0,2]) (by decide) (by decide)

private def p526431 : Perm (Fin 6) := mkPerm (![4,1,5,3,2,0]) (![5,1,4,3,0,2]) (by decide) (by decide)

private def p531246 : Perm (Fin 6) := mkPerm (![4,2,0,1,3,5]) (![2,3,1,4,0,5]) (by decide) (by decide)

private def p531264 : Perm (Fin 6) := mkPerm (![4,2,0,1,5,3]) (![2,3,1,5,0,4]) (by decide) (by decide)

private def p531426 : Perm (Fin 6) := mkPerm (![4,2,0,3,1,5]) (![2,4,1,3,0,5]) (by decide) (by decide)

private def p531462 : Perm (Fin 6) := mkPerm (![4,2,0,3,5,1]) (![2,5,1,3,0,4]) (by decide) (by decide)

private def p531624 : Perm (Fin 6) := mkPerm (![4,2,0,5,1,3]) (![2,4,1,5,0,3]) (by decide) (by decide)

private def p531642 : Perm (Fin 6) := mkPerm (![4,2,0,5,3,1]) (![2,5,1,4,0,3]) (by decide) (by decide)

private def p532146 : Perm (Fin 6) := mkPerm (![4,2,1,0,3,5]) (![3,2,1,4,0,5]) (by decide) (by decide)

private def p532164 : Perm (Fin 6) := mkPerm (![4,2,1,0,5,3]) (![3,2,1,5,0,4]) (by decide) (by decide)

private def p532416 : Perm (Fin 6) := mkPerm (![4,2,1,3,0,5]) (![4,2,1,3,0,5]) (by decide) (by decide)

private def p532461 : Perm (Fin 6) := mkPerm (![4,2,1,3,5,0]) (![5,2,1,3,0,4]) (by decide) (by decide)

private def p532641 : Perm (Fin 6) := mkPerm (![4,2,1,5,3,0]) (![5,2,1,4,0,3]) (by decide) (by decide)

private def p534126 : Perm (Fin 6) := mkPerm (![4,2,3,0,1,5]) (![3,4,1,2,0,5]) (by decide) (by decide)

private def p534162 : Perm (Fin 6) := mkPerm (![4,2,3,0,5,1]) (![3,5,1,2,0,4]) (by decide) (by decide)

private def p534216 : Perm (Fin 6) := mkPerm (![4,2,3,1,0,5]) (![4,3,1,2,0,5]) (by decide) (by decide)

private def p534261 : Perm (Fin 6) := mkPerm (![4,2,3,1,5,0]) (![5,3,1,2,0,4]) (by decide) (by decide)

private def p534612 : Perm (Fin 6) := mkPerm (![4,2,3,5,0,1]) (![4,5,1,2,0,3]) (by decide) (by decide)

private def p534621 : Perm (Fin 6) := mkPerm (![4,2,3,5,1,0]) (![5,4,1,2,0,3]) (by decide) (by decide)

private def p536124 : Perm (Fin 6) := mkPerm (![4,2,5,0,1,3]) (![3,4,1,5,0,2]) (by decide) (by decide)

private def p536214 : Perm (Fin 6) := mkPerm (![4,2,5,1,0,3]) (![4,3,1,5,0,2]) (by decide) (by decide)

private def p536241 : Perm (Fin 6) := mkPerm (![4,2,5,1,3,0]) (![5,3,1,4,0,2]) (by decide) (by decide)

private def p536412 : Perm (Fin 6) := mkPerm (![4,2,5,3,0,1]) (![4,5,1,3,0,2]) (by decide) (by decide)

private def p536421 : Perm (Fin 6) := mkPerm (![4,2,5,3,1,0]) (![5,4,1,3,0,2]) (by decide) (by decide)

private def p541236 : Perm (Fin 6) := mkPerm (![4,3,0,1,2,5]) (![2,3,4,1,0,5]) (by decide) (by decide)

private def p541263 : Perm (Fin 6) := mkPerm (![4,3,0,1,5,2]) (![2,3,5,1,0,4]) (by decide) (by decide)

private def p541326 : Perm (Fin 6) := mkPerm (![4,3,0,2,1,5]) (![2,4,3,1,0,5]) (by decide) (by decide)

private def p541362 : Perm (Fin 6) := mkPerm (![4,3,0,2,5,1]) (![2,5,3,1,0,4]) (by decide) (by decide)

private def p541623 : Perm (Fin 6) := mkPerm (![4,3,0,5,1,2]) (![2,4,5,1,0,3]) (by decide) (by decide)

private def p542136 : Perm (Fin 6) := mkPerm (![4,3,1,0,2,5]) (![3,2,4,1,0,5]) (by decide) (by decide)

private def p542316 : Perm (Fin 6) := mkPerm (![4,3,1,2,0,5]) (![4,2,3,1,0,5]) (by decide) (by decide)

private def p542361 : Perm (Fin 6) := mkPerm (![4,3,1,2,5,0]) (![5,2,3,1,0,4]) (by decide) (by decide)

private def p542631 : Perm (Fin 6) := mkPerm (![4,3,1,5,2,0]) (![5,2,4,1,0,3]) (by decide) (by decide)

private def p543126 : Perm (Fin 6) := mkPerm (![4,3,2,0,1,5]) (![3,4,2,1,0,5]) (by decide) (by decide)

private def p543162 : Perm (Fin 6) := mkPerm (![4,3,2,0,5,1]) (![3,5,2,1,0,4]) (by decide) (by decide)

private def p543216 : Perm (Fin 6) := mkPerm (![4,3,2,1,0,5]) (![4,3,2,1,0,5]) (by decide) (by decide)

private def p543261 : Perm (Fin 6) := mkPerm (![4,3,2,1,5,0]) (![5,3,2,1,0,4]) (by decide) (by decide)

private def p543612 : Perm (Fin 6) := mkPerm (![4,3,2,5,0,1]) (![4,5,2,1,0,3]) (by decide) (by decide)

private def p543621 : Perm (Fin 6) := mkPerm (![4,3,2,5,1,0]) (![5,4,2,1,0,3]) (by decide) (by decide)

private def p546123 : Perm (Fin 6) := mkPerm (![4,3,5,0,1,2]) (![3,4,5,1,0,2]) (by decide) (by decide)

private def p546231 : Perm (Fin 6) := mkPerm (![4,3,5,1,2,0]) (![5,3,4,1,0,2]) (by decide) (by decide)

private def p546312 : Perm (Fin 6) := mkPerm (![4,3,5,2,0,1]) (![4,5,3,1,0,2]) (by decide) (by decide)

private def p546321 : Perm (Fin 6) := mkPerm (![4,3,5,2,1,0]) (![5,4,3,1,0,2]) (by decide) (by decide)

private def p561234 : Perm (Fin 6) := mkPerm (![4,5,0,1,2,3]) (![2,3,4,5,0,1]) (by decide) (by decide)

private def p561243 : Perm (Fin 6) := mkPerm (![4,5,0,1,3,2]) (![2,3,5,4,0,1]) (by decide) (by decide)

private def p561342 : Perm (Fin 6) := mkPerm (![4,5,0,2,3,1]) (![2,5,3,4,0,1]) (by decide) (by decide)

private def p561423 : Perm (Fin 6) := mkPerm (![4,5,0,3,1,2]) (![2,4,5,3,0,1]) (by decide) (by decide)

private def p561432 : Perm (Fin 6) := mkPerm (![4,5,0,3,2,1]) (![2,5,4,3,0,1]) (by decide) (by decide)

private def p562134 : Perm (Fin 6) := mkPerm (![4,5,1,0,2,3]) (![3,2,4,5,0,1]) (by decide) (by decide)

private def p562143 : Perm (Fin 6) := mkPerm (![4,5,1,0,3,2]) (![3,2,5,4,0,1]) (by decide) (by decide)

private def p562314 : Perm (Fin 6) := mkPerm (![4,5,1,2,0,3]) (![4,2,3,5,0,1]) (by decide) (by decide)

private def p562341 : Perm (Fin 6) := mkPerm (![4,5,1,2,3,0]) (![5,2,3,4,0,1]) (by decide) (by decide)

private def p562413 : Perm (Fin 6) := mkPerm (![4,5,1,3,0,2]) (![4,2,5,3,0,1]) (by decide) (by decide)

private def p562431 : Perm (Fin 6) := mkPerm (![4,5,1,3,2,0]) (![5,2,4,3,0,1]) (by decide) (by decide)

private def p563124 : Perm (Fin 6) := mkPerm (![4,5,2,0,1,3]) (![3,4,2,5,0,1]) (by decide) (by decide)

private def p563142 : Perm (Fin 6) := mkPerm (![4,5,2,0,3,1]) (![3,5,2,4,0,1]) (by decide) (by decide)

private def p563214 : Perm (Fin 6) := mkPerm (![4,5,2,1,0,3]) (![4,3,2,5,0,1]) (by decide) (by decide)

private def p563241 : Perm (Fin 6) := mkPerm (![4,5,2,1,3,0]) (![5,3,2,4,0,1]) (by decide) (by decide)

private def p563412 : Perm (Fin 6) := mkPerm (![4,5,2,3,0,1]) (![4,5,2,3,0,1]) (by decide) (by decide)

private def p563421 : Perm (Fin 6) := mkPerm (![4,5,2,3,1,0]) (![5,4,2,3,0,1]) (by decide) (by decide)

private def p564123 : Perm (Fin 6) := mkPerm (![4,5,3,0,1,2]) (![3,4,5,2,0,1]) (by decide) (by decide)

private def p564132 : Perm (Fin 6) := mkPerm (![4,5,3,0,2,1]) (![3,5,4,2,0,1]) (by decide) (by decide)

private def p564213 : Perm (Fin 6) := mkPerm (![4,5,3,1,0,2]) (![4,3,5,2,0,1]) (by decide) (by decide)

private def p564231 : Perm (Fin 6) := mkPerm (![4,5,3,1,2,0]) (![5,3,4,2,0,1]) (by decide) (by decide)

private def p564312 : Perm (Fin 6) := mkPerm (![4,5,3,2,0,1]) (![4,5,3,2,0,1]) (by decide) (by decide)

private def p564321 : Perm (Fin 6) := mkPerm (![4,5,3,2,1,0]) (![5,4,3,2,0,1]) (by decide) (by decide)

private def p612345 : Perm (Fin 6) := mkPerm (![5,0,1,2,3,4]) (![1,2,3,4,5,0]) (by decide) (by decide)

private def p612354 : Perm (Fin 6) := mkPerm (![5,0,1,2,4,3]) (![1,2,3,5,4,0]) (by decide) (by decide)

private def p612435 : Perm (Fin 6) := mkPerm (![5,0,1,3,2,4]) (![1,2,4,3,5,0]) (by decide) (by decide)

private def p612453 : Perm (Fin 6) := mkPerm (![5,0,1,3,4,2]) (![1,2,5,3,4,0]) (by decide) (by decide)

private def p612534 : Perm (Fin 6) := mkPerm (![5,0,1,4,2,3]) (![1,2,4,5,3,0]) (by decide) (by decide)

private def p612543 : Perm (Fin 6) := mkPerm (![5,0,1,4,3,2]) (![1,2,5,4,3,0]) (by decide) (by decide)

private def p613245 : Perm (Fin 6) := mkPerm (![5,0,2,1,3,4]) (![1,3,2,4,5,0]) (by decide) (by decide)

private def p613254 : Perm (Fin 6) := mkPerm (![5,0,2,1,4,3]) (![1,3,2,5,4,0]) (by decide) (by decide)

private def p613425 : Perm (Fin 6) := mkPerm (![5,0,2,3,1,4]) (![1,4,2,3,5,0]) (by decide) (by decide)

private def p613452 : Perm (Fin 6) := mkPerm (![5,0,2,3,4,1]) (![1,5,2,3,4,0]) (by decide) (by decide)

private def p613524 : Perm (Fin 6) := mkPerm (![5,0,2,4,1,3]) (![1,4,2,5,3,0]) (by decide) (by decide)

private def p613542 : Perm (Fin 6) := mkPerm (![5,0,2,4,3,1]) (![1,5,2,4,3,0]) (by decide) (by decide)

private def p614235 : Perm (Fin 6) := mkPerm (![5,0,3,1,2,4]) (![1,3,4,2,5,0]) (by decide) (by decide)

private def p614253 : Perm (Fin 6) := mkPerm (![5,0,3,1,4,2]) (![1,3,5,2,4,0]) (by decide) (by decide)

private def p614325 : Perm (Fin 6) := mkPerm (![5,0,3,2,1,4]) (![1,4,3,2,5,0]) (by decide) (by decide)

private def p614352 : Perm (Fin 6) := mkPerm (![5,0,3,2,4,1]) (![1,5,3,2,4,0]) (by decide) (by decide)

private def p614523 : Perm (Fin 6) := mkPerm (![5,0,3,4,1,2]) (![1,4,5,2,3,0]) (by decide) (by decide)

private def p614532 : Perm (Fin 6) := mkPerm (![5,0,3,4,2,1]) (![1,5,4,2,3,0]) (by decide) (by decide)

private def p615234 : Perm (Fin 6) := mkPerm (![5,0,4,1,2,3]) (![1,3,4,5,2,0]) (by decide) (by decide)

private def p615243 : Perm (Fin 6) := mkPerm (![5,0,4,1,3,2]) (![1,3,5,4,2,0]) (by decide) (by decide)

private def p615324 : Perm (Fin 6) := mkPerm (![5,0,4,2,1,3]) (![1,4,3,5,2,0]) (by decide) (by decide)

private def p615342 : Perm (Fin 6) := mkPerm (![5,0,4,2,3,1]) (![1,5,3,4,2,0]) (by decide) (by decide)

private def p615423 : Perm (Fin 6) := mkPerm (![5,0,4,3,1,2]) (![1,4,5,3,2,0]) (by decide) (by decide)

private def p615432 : Perm (Fin 6) := mkPerm (![5,0,4,3,2,1]) (![1,5,4,3,2,0]) (by decide) (by decide)

private def p621345 : Perm (Fin 6) := mkPerm (![5,1,0,2,3,4]) (![2,1,3,4,5,0]) (by decide) (by decide)

private def p621354 : Perm (Fin 6) := mkPerm (![5,1,0,2,4,3]) (![2,1,3,5,4,0]) (by decide) (by decide)

private def p621435 : Perm (Fin 6) := mkPerm (![5,1,0,3,2,4]) (![2,1,4,3,5,0]) (by decide) (by decide)

private def p621453 : Perm (Fin 6) := mkPerm (![5,1,0,3,4,2]) (![2,1,5,3,4,0]) (by decide) (by decide)

private def p621534 : Perm (Fin 6) := mkPerm (![5,1,0,4,2,3]) (![2,1,4,5,3,0]) (by decide) (by decide)

private def p621543 : Perm (Fin 6) := mkPerm (![5,1,0,4,3,2]) (![2,1,5,4,3,0]) (by decide) (by decide)

private def p623145 : Perm (Fin 6) := mkPerm (![5,1,2,0,3,4]) (![3,1,2,4,5,0]) (by decide) (by decide)

private def p623154 : Perm (Fin 6) := mkPerm (![5,1,2,0,4,3]) (![3,1,2,5,4,0]) (by decide) (by decide)

private def p623415 : Perm (Fin 6) := mkPerm (![5,1,2,3,0,4]) (![4,1,2,3,5,0]) (by decide) (by decide)

private def p623451 : Perm (Fin 6) := mkPerm (![5,1,2,3,4,0]) (![5,1,2,3,4,0]) (by decide) (by decide)

private def p623514 : Perm (Fin 6) := mkPerm (![5,1,2,4,0,3]) (![4,1,2,5,3,0]) (by decide) (by decide)

private def p623541 : Perm (Fin 6) := mkPerm (![5,1,2,4,3,0]) (![5,1,2,4,3,0]) (by decide) (by decide)

private def p624135 : Perm (Fin 6) := mkPerm (![5,1,3,0,2,4]) (![3,1,4,2,5,0]) (by decide) (by decide)

private def p624153 : Perm (Fin 6) := mkPerm (![5,1,3,0,4,2]) (![3,1,5,2,4,0]) (by decide) (by decide)

private def p624315 : Perm (Fin 6) := mkPerm (![5,1,3,2,0,4]) (![4,1,3,2,5,0]) (by decide) (by decide)

private def p624351 : Perm (Fin 6) := mkPerm (![5,1,3,2,4,0]) (![5,1,3,2,4,0]) (by decide) (by decide)

private def p624513 : Perm (Fin 6) := mkPerm (![5,1,3,4,0,2]) (![4,1,5,2,3,0]) (by decide) (by decide)

private def p624531 : Perm (Fin 6) := mkPerm (![5,1,3,4,2,0]) (![5,1,4,2,3,0]) (by decide) (by decide)

private def p625134 : Perm (Fin 6) := mkPerm (![5,1,4,0,2,3]) (![3,1,4,5,2,0]) (by decide) (by decide)

private def p625143 : Perm (Fin 6) := mkPerm (![5,1,4,0,3,2]) (![3,1,5,4,2,0]) (by decide) (by decide)

private def p625314 : Perm (Fin 6) := mkPerm (![5,1,4,2,0,3]) (![4,1,3,5,2,0]) (by decide) (by decide)

private def p625341 : Perm (Fin 6) := mkPerm (![5,1,4,2,3,0]) (![5,1,3,4,2,0]) (by decide) (by decide)

private def p625413 : Perm (Fin 6) := mkPerm (![5,1,4,3,0,2]) (![4,1,5,3,2,0]) (by decide) (by decide)

private def p625431 : Perm (Fin 6) := mkPerm (![5,1,4,3,2,0]) (![5,1,4,3,2,0]) (by decide) (by decide)

private def p631245 : Perm (Fin 6) := mkPerm (![5,2,0,1,3,4]) (![2,3,1,4,5,0]) (by decide) (by decide)

private def p631254 : Perm (Fin 6) := mkPerm (![5,2,0,1,4,3]) (![2,3,1,5,4,0]) (by decide) (by decide)

private def p631425 : Perm (Fin 6) := mkPerm (![5,2,0,3,1,4]) (![2,4,1,3,5,0]) (by decide) (by decide)

private def p631452 : Perm (Fin 6) := mkPerm (![5,2,0,3,4,1]) (![2,5,1,3,4,0]) (by decide) (by decide)

private def p631524 : Perm (Fin 6) := mkPerm (![5,2,0,4,1,3]) (![2,4,1,5,3,0]) (by decide) (by decide)

private def p631542 : Perm (Fin 6) := mkPerm (![5,2,0,4,3,1]) (![2,5,1,4,3,0]) (by decide) (by decide)

private def p632145 : Perm (Fin 6) := mkPerm (![5,2,1,0,3,4]) (![3,2,1,4,5,0]) (by decide) (by decide)

private def p632154 : Perm (Fin 6) := mkPerm (![5,2,1,0,4,3]) (![3,2,1,5,4,0]) (by decide) (by decide)

private def p632415 : Perm (Fin 6) := mkPerm (![5,2,1,3,0,4]) (![4,2,1,3,5,0]) (by decide) (by decide)

private def p632451 : Perm (Fin 6) := mkPerm (![5,2,1,3,4,0]) (![5,2,1,3,4,0]) (by decide) (by decide)

private def p632514 : Perm (Fin 6) := mkPerm (![5,2,1,4,0,3]) (![4,2,1,5,3,0]) (by decide) (by decide)

private def p632541 : Perm (Fin 6) := mkPerm (![5,2,1,4,3,0]) (![5,2,1,4,3,0]) (by decide) (by decide)

private def p634125 : Perm (Fin 6) := mkPerm (![5,2,3,0,1,4]) (![3,4,1,2,5,0]) (by decide) (by decide)

private def p634152 : Perm (Fin 6) := mkPerm (![5,2,3,0,4,1]) (![3,5,1,2,4,0]) (by decide) (by decide)

private def p634215 : Perm (Fin 6) := mkPerm (![5,2,3,1,0,4]) (![4,3,1,2,5,0]) (by decide) (by decide)

private def p634251 : Perm (Fin 6) := mkPerm (![5,2,3,1,4,0]) (![5,3,1,2,4,0]) (by decide) (by decide)

private def p634512 : Perm (Fin 6) := mkPerm (![5,2,3,4,0,1]) (![4,5,1,2,3,0]) (by decide) (by decide)

private def p634521 : Perm (Fin 6) := mkPerm (![5,2,3,4,1,0]) (![5,4,1,2,3,0]) (by decide) (by decide)

private def p635124 : Perm (Fin 6) := mkPerm (![5,2,4,0,1,3]) (![3,4,1,5,2,0]) (by decide) (by decide)

private def p635142 : Perm (Fin 6) := mkPerm (![5,2,4,0,3,1]) (![3,5,1,4,2,0]) (by decide) (by decide)

private def p635214 : Perm (Fin 6) := mkPerm (![5,2,4,1,0,3]) (![4,3,1,5,2,0]) (by decide) (by decide)

private def p635241 : Perm (Fin 6) := mkPerm (![5,2,4,1,3,0]) (![5,3,1,4,2,0]) (by decide) (by decide)

private def p635412 : Perm (Fin 6) := mkPerm (![5,2,4,3,0,1]) (![4,5,1,3,2,0]) (by decide) (by decide)

private def p635421 : Perm (Fin 6) := mkPerm (![5,2,4,3,1,0]) (![5,4,1,3,2,0]) (by decide) (by decide)

private def p641235 : Perm (Fin 6) := mkPerm (![5,3,0,1,2,4]) (![2,3,4,1,5,0]) (by decide) (by decide)

private def p641253 : Perm (Fin 6) := mkPerm (![5,3,0,1,4,2]) (![2,3,5,1,4,0]) (by decide) (by decide)

private def p641325 : Perm (Fin 6) := mkPerm (![5,3,0,2,1,4]) (![2,4,3,1,5,0]) (by decide) (by decide)

private def p641352 : Perm (Fin 6) := mkPerm (![5,3,0,2,4,1]) (![2,5,3,1,4,0]) (by decide) (by decide)

private def p641523 : Perm (Fin 6) := mkPerm (![5,3,0,4,1,2]) (![2,4,5,1,3,0]) (by decide) (by decide)

private def p641532 : Perm (Fin 6) := mkPerm (![5,3,0,4,2,1]) (![2,5,4,1,3,0]) (by decide) (by decide)

private def p642135 : Perm (Fin 6) := mkPerm (![5,3,1,0,2,4]) (![3,2,4,1,5,0]) (by decide) (by decide)

private def p642153 : Perm (Fin 6) := mkPerm (![5,3,1,0,4,2]) (![3,2,5,1,4,0]) (by decide) (by decide)

private def p642315 : Perm (Fin 6) := mkPerm (![5,3,1,2,0,4]) (![4,2,3,1,5,0]) (by decide) (by decide)

private def p642351 : Perm (Fin 6) := mkPerm (![5,3,1,2,4,0]) (![5,2,3,1,4,0]) (by decide) (by decide)

private def p642513 : Perm (Fin 6) := mkPerm (![5,3,1,4,0,2]) (![4,2,5,1,3,0]) (by decide) (by decide)

private def p642531 : Perm (Fin 6) := mkPerm (![5,3,1,4,2,0]) (![5,2,4,1,3,0]) (by decide) (by decide)

private def p643125 : Perm (Fin 6) := mkPerm (![5,3,2,0,1,4]) (![3,4,2,1,5,0]) (by decide) (by decide)

private def p643152 : Perm (Fin 6) := mkPerm (![5,3,2,0,4,1]) (![3,5,2,1,4,0]) (by decide) (by decide)

private def p643215 : Perm (Fin 6) := mkPerm (![5,3,2,1,0,4]) (![4,3,2,1,5,0]) (by decide) (by decide)

private def p643251 : Perm (Fin 6) := mkPerm (![5,3,2,1,4,0]) (![5,3,2,1,4,0]) (by decide) (by decide)

private def p643512 : Perm (Fin 6) := mkPerm (![5,3,2,4,0,1]) (![4,5,2,1,3,0]) (by decide) (by decide)

private def p643521 : Perm (Fin 6) := mkPerm (![5,3,2,4,1,0]) (![5,4,2,1,3,0]) (by decide) (by decide)

private def p645123 : Perm (Fin 6) := mkPerm (![5,3,4,0,1,2]) (![3,4,5,1,2,0]) (by decide) (by decide)

private def p645132 : Perm (Fin 6) := mkPerm (![5,3,4,0,2,1]) (![3,5,4,1,2,0]) (by decide) (by decide)

private def p645213 : Perm (Fin 6) := mkPerm (![5,3,4,1,0,2]) (![4,3,5,1,2,0]) (by decide) (by decide)

private def p645231 : Perm (Fin 6) := mkPerm (![5,3,4,1,2,0]) (![5,3,4,1,2,0]) (by decide) (by decide)

private def p645312 : Perm (Fin 6) := mkPerm (![5,3,4,2,0,1]) (![4,5,3,1,2,0]) (by decide) (by decide)

private def p645321 : Perm (Fin 6) := mkPerm (![5,3,4,2,1,0]) (![5,4,3,1,2,0]) (by decide) (by decide)

private def p651234 : Perm (Fin 6) := mkPerm (![5,4,0,1,2,3]) (![2,3,4,5,1,0]) (by decide) (by decide)

private def p651243 : Perm (Fin 6) := mkPerm (![5,4,0,1,3,2]) (![2,3,5,4,1,0]) (by decide) (by decide)

private def p651324 : Perm (Fin 6) := mkPerm (![5,4,0,2,1,3]) (![2,4,3,5,1,0]) (by decide) (by decide)

private def p651342 : Perm (Fin 6) := mkPerm (![5,4,0,2,3,1]) (![2,5,3,4,1,0]) (by decide) (by decide)

private def p651423 : Perm (Fin 6) := mkPerm (![5,4,0,3,1,2]) (![2,4,5,3,1,0]) (by decide) (by decide)

private def p651432 : Perm (Fin 6) := mkPerm (![5,4,0,3,2,1]) (![2,5,4,3,1,0]) (by decide) (by decide)

private def p652134 : Perm (Fin 6) := mkPerm (![5,4,1,0,2,3]) (![3,2,4,5,1,0]) (by decide) (by decide)

private def p652143 : Perm (Fin 6) := mkPerm (![5,4,1,0,3,2]) (![3,2,5,4,1,0]) (by decide) (by decide)

private def p652314 : Perm (Fin 6) := mkPerm (![5,4,1,2,0,3]) (![4,2,3,5,1,0]) (by decide) (by decide)

private def p652341 : Perm (Fin 6) := mkPerm (![5,4,1,2,3,0]) (![5,2,3,4,1,0]) (by decide) (by decide)

private def p652413 : Perm (Fin 6) := mkPerm (![5,4,1,3,0,2]) (![4,2,5,3,1,0]) (by decide) (by decide)

private def p652431 : Perm (Fin 6) := mkPerm (![5,4,1,3,2,0]) (![5,2,4,3,1,0]) (by decide) (by decide)

private def p653124 : Perm (Fin 6) := mkPerm (![5,4,2,0,1,3]) (![3,4,2,5,1,0]) (by decide) (by decide)

private def p653142 : Perm (Fin 6) := mkPerm (![5,4,2,0,3,1]) (![3,5,2,4,1,0]) (by decide) (by decide)

private def p653214 : Perm (Fin 6) := mkPerm (![5,4,2,1,0,3]) (![4,3,2,5,1,0]) (by decide) (by decide)

private def p653241 : Perm (Fin 6) := mkPerm (![5,4,2,1,3,0]) (![5,3,2,4,1,0]) (by decide) (by decide)

private def p653412 : Perm (Fin 6) := mkPerm (![5,4,2,3,0,1]) (![4,5,2,3,1,0]) (by decide) (by decide)

private def p653421 : Perm (Fin 6) := mkPerm (![5,4,2,3,1,0]) (![5,4,2,3,1,0]) (by decide) (by decide)

private def p654123 : Perm (Fin 6) := mkPerm (![5,4,3,0,1,2]) (![3,4,5,2,1,0]) (by decide) (by decide)

private def p654132 : Perm (Fin 6) := mkPerm (![5,4,3,0,2,1]) (![3,5,4,2,1,0]) (by decide) (by decide)

private def p654213 : Perm (Fin 6) := mkPerm (![5,4,3,1,0,2]) (![4,3,5,2,1,0]) (by decide) (by decide)

private def p654231 : Perm (Fin 6) := mkPerm (![5,4,3,1,2,0]) (![5,3,4,2,1,0]) (by decide) (by decide)

private def p654312 : Perm (Fin 6) := mkPerm (![5,4,3,2,0,1]) (![4,5,3,2,1,0]) (by decide) (by decide)

private def p654321 : Perm (Fin 6) := mkPerm (![5,4,3,2,1,0]) (![5,4,3,2,1,0]) (by decide) (by decide)

private def table : List {p : Perm (Fin 6) // Reached p} := [
⟨p123456,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp123456))))) (by decide)⟩,
⟨p213456,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp123465))))) (by decide)⟩,
⟨p231456,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp123564)))) (by decide)⟩,
⟨p234156,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp124563)))) (by decide)⟩,
⟨p234516,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp134562)))) (by decide)⟩,
⟨p234561,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp165432)))) (by decide)⟩,
⟨p132456,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp123546))))) (by decide)⟩,
⟨p312456,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp123564))))) (by decide)⟩,
⟨p321456,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp123654))))) (by decide)⟩,
⟨p324156,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp124653)))) (by decide)⟩,
⟨p324516,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp134652)))) (by decide)⟩,
⟨p324561,rename (Reached.transpose (Reached.reflect (rp156432))) (by decide)⟩,
⟨p134256,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp124536)))) (by decide)⟩,
⟨p314256,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp124635)))) (by decide)⟩,
⟨p341256,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp125634))))) (by decide)⟩,
⟨p342156,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp125643)))) (by decide)⟩,
⟨p342516,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp135642)))) (by decide)⟩,
⟨p342561,rename (Reached.transpose (Reached.reflect (rp146532))) (by decide)⟩,
⟨p134526,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp134526)))) (by decide)⟩,
⟨p314526,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp134625)))) (by decide)⟩,
⟨p341526,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp135624)))) (by decide)⟩,
⟨p345126,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp145623)))) (by decide)⟩,
⟨p345216,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp145632)))) (by decide)⟩,
⟨p345261,rename (Reached.transpose (Reached.reflect (rp136542))) (by decide)⟩,
⟨p134562,rename (rp134562) (by decide)⟩,
⟨p314562,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp234615)))) (by decide)⟩,
⟨p341562,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp235614)))) (by decide)⟩,
⟨p345162,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp245613)))) (by decide)⟩,
⟨p345612,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp216543)))) (by decide)⟩,
⟨p345621,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp126543)))) (by decide)⟩,
⟨p124356,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp124356))))) (by decide)⟩,
⟨p214356,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp124365))))) (by decide)⟩,
⟨p241356,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp124635))))) (by decide)⟩,
⟨p243156,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp125463)))) (by decide)⟩,
⟨p243516,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp135462)))) (by decide)⟩,
⟨p243561,rename (Reached.transpose (Reached.reflect (rp164532))) (by decide)⟩,
⟨p142356,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp124536))))) (by decide)⟩,
⟨p412356,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp124563))))) (by decide)⟩,
⟨p421356,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp124653))))) (by decide)⟩,
⟨p423156,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp126453))))) (by decide)⟩,
⟨p423516,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp136452)))) (by decide)⟩,
⟨p423561,rename (Reached.transpose (Reached.reflect (rp154632))) (by decide)⟩,
⟨p143256,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp125436))))) (by decide)⟩,
⟨p413256,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp125463))))) (by decide)⟩,
⟨p431256,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp125643))))) (by decide)⟩,
⟨p432156,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp126543))))) (by decide)⟩,
⟨p432516,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp136542)))) (by decide)⟩,
⟨p432561,rename (Reached.transpose (Reached.reflect (rp145632))) (by decide)⟩,
⟨p143526,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp135426)))) (by decide)⟩,
⟨p413526,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp136425)))) (by decide)⟩,
⟨p431526,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp136524)))) (by decide)⟩,
⟨p435126,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp146523)))) (by decide)⟩,
⟨p435216,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp146532)))) (by decide)⟩,
⟨p435261,rename (Reached.transpose (Reached.reflect (rp135642))) (by decide)⟩,
⟨p143562,rename (rp143562) (by decide)⟩,
⟨p413562,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp236415)))) (by decide)⟩,
⟨p431562,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp236514)))) (by decide)⟩,
⟨p435162,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp246513)))) (by decide)⟩,
⟨p435612,rename (Reached.transpose (Reached.reflect (rp215643))) (by decide)⟩,
⟨p435621,rename (Reached.transpose (Reached.reflect (rp125643))) (by decide)⟩,
⟨p124536,rename (rp124536) (by decide)⟩,
⟨p214536,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp134265)))) (by decide)⟩,
⟨p241536,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp135264)))) (by decide)⟩,
⟨p245136,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp145263)))) (by decide)⟩,
⟨p245316,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp145362)))) (by decide)⟩,
⟨p245361,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp163542)))) (by decide)⟩,
⟨p142536,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp135246)))) (by decide)⟩,
⟨p412536,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp136245)))) (by decide)⟩,
⟨p421536,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp136254)))) (by decide)⟩,
⟨p425136,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp146253))))) (by decide)⟩,
⟨p425316,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp146352)))) (by decide)⟩,
⟨p425361,rename (Reached.transpose (Reached.reflect (rp153642))) (by decide)⟩,
⟨p145236,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp145236))))) (by decide)⟩,
⟨p415236,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp145263))))) (by decide)⟩,
⟨p451236,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp145623))))) (by decide)⟩,
⟨p452136,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp146523))))) (by decide)⟩,
⟨p452316,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp156342)))) (by decide)⟩,
⟨p452361,rename (Reached.transpose (Reached.reflect (rp143652))) (by decide)⟩,
⟨p145326,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp145326)))) (by decide)⟩,
⟨p415326,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp146325)))) (by decide)⟩,
⟨p451326,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp154623))))) (by decide)⟩,
⟨p453126,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp156423))))) (by decide)⟩,
⟨p453216,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp156432)))) (by decide)⟩,
⟨p453261,rename (Reached.transpose (Reached.reflect (rp134652))) (by decide)⟩,
⟨p145362,rename (rp145362) (by decide)⟩,
⟨p415362,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp246315)))) (by decide)⟩,
⟨p451362,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp256314)))) (by decide)⟩,
⟨p453162,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp256413)))) (by decide)⟩,
⟨p453612,rename (Reached.transpose (Reached.reflect (rp214653))) (by decide)⟩,
⟨p453621,rename (Reached.transpose (Reached.reflect (rp124653))) (by decide)⟩,
⟨p124563,rename (rp124563) (by decide)⟩,
⟨p214563,rename (rp214563) (by decide)⟩,
⟨p241563,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp235164)))) (by decide)⟩,
⟨p245163,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp245163)))) (by decide)⟩,
⟨p245613,rename (rp245613) (by decide)⟩,
⟨p245631,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp136542)))) (by decide)⟩,
⟨p142563,rename (Reached.transpose (rp136245)) (by decide)⟩,
⟨p412563,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp236145)))) (by decide)⟩,
⟨p421563,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp236154)))) (by decide)⟩,
⟨p425163,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp246153)))) (by decide)⟩,
⟨p425613,rename (Reached.transpose (Reached.reflect (rp251643))) (by decide)⟩,
⟨p425631,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp136524)))) (by decide)⟩,
⟨p145263,rename (rp145263) (by decide)⟩,
⟨p415263,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp246135)))) (by decide)⟩,
⟨p451263,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp256134)))) (by decide)⟩,
⟨p452163,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp256143)))) (by decide)⟩,
⟨p452613,rename (Reached.transpose (Reached.reflect (rp241653))) (by decide)⟩,
⟨p452631,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp136254)))) (by decide)⟩,
⟨p145623,rename (rp145623) (by decide)⟩,
⟨p415623,rename (Reached.transpose (rp256134)) (by decide)⟩,
⟨p456123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp321654)))) (by decide)⟩,
⟨p456213,rename (Reached.transpose (Reached.reflect (rp231654))) (by decide)⟩,
⟨p456231,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp132654)))) (by decide)⟩,
⟨p145632,rename (rp145632) (by decide)⟩,
⟨p415632,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp236514)))) (by decide)⟩,
⟨p451632,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp236154)))) (by decide)⟩,
⟨p456132,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp231654)))) (by decide)⟩,
⟨p456312,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp213654)))) (by decide)⟩,
⟨p456321,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp123654)))) (by decide)⟩,
⟨p123546,rename (Reached.transpose (rp123546)) (by decide)⟩,
⟨p213546,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp132465))))) (by decide)⟩,
⟨p231546,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp132564)))) (by decide)⟩,
⟨p235146,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp136245))))) (by decide)⟩,
⟨p235416,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp143562)))) (by decide)⟩,
⟨p235461,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp164532)))) (by decide)⟩,
⟨p132546,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp132546))))) (by decide)⟩,
⟨p312546,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp132564))))) (by decide)⟩,
⟨p321546,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp132654))))) (by decide)⟩,
⟨p325146,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp136254))))) (by decide)⟩,
⟨p325416,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp143652)))) (by decide)⟩,
⟨p325461,rename (Reached.transpose (Reached.reflect (rp156342))) (by decide)⟩,
⟨p135246,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp135246))))) (by decide)⟩,
⟨p315246,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp135264))))) (by decide)⟩,
⟨p351246,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp135624))))) (by decide)⟩,
⟨p352146,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp136524))))) (by decide)⟩,
⟨p352416,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp153642)))) (by decide)⟩,
⟨p352461,rename (Reached.transpose (Reached.reflect (rp146352))) (by decide)⟩,
⟨p135426,rename (rp135426) (by decide)⟩,
⟨p315426,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp143625)))) (by decide)⟩,
⟨p351426,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp153624))))) (by decide)⟩,
⟨p354126,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp154623)))) (by decide)⟩,
⟨p354216,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp154632)))) (by decide)⟩,
⟨p354261,rename (Reached.transpose (Reached.reflect (rp136452))) (by decide)⟩,
⟨p135462,rename (rp135462) (by decide)⟩,
⟨p315462,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp243615)))) (by decide)⟩,
⟨p351462,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp253614)))) (by decide)⟩,
⟨p354162,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp254613)))) (by decide)⟩,
⟨p354612,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp216453)))) (by decide)⟩,
⟨p354621,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp126453)))) (by decide)⟩,
⟨p125346,rename (Reached.transpose (rp124536)) (by decide)⟩,
⟨p215346,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp134265))))) (by decide)⟩,
⟨p251346,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp134625))))) (by decide)⟩,
⟨p253146,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp136425))))) (by decide)⟩,
⟨p253416,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp153462)))) (by decide)⟩,
⟨p253461,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp164352)))) (by decide)⟩,
⟨p152346,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp134526))))) (by decide)⟩,
⟨p512346,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp134562))))) (by decide)⟩,
⟨p521346,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp134652))))) (by decide)⟩,
⟨p523146,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp136452))))) (by decide)⟩,
⟨p523416,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp163452))))) (by decide)⟩,
⟨p523461,rename (Reached.transpose (Reached.reflect (rp154362))) (by decide)⟩,
⟨p153246,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp135426))))) (by decide)⟩,
⟨p513246,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp135462))))) (by decide)⟩,
⟨p531246,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp135642))))) (by decide)⟩,
⟨p532146,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp136542))))) (by decide)⟩,
⟨p532416,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp163542))))) (by decide)⟩,
⟨p532461,rename (Reached.transpose (Reached.reflect (rp145362))) (by decide)⟩,
⟨p153426,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp153426))))) (by decide)⟩,
⟨p513426,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp153462))))) (by decide)⟩,
⟨p531426,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp153642))))) (by decide)⟩,
⟨p534126,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp156342))))) (by decide)⟩,
⟨p534216,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp164532)))) (by decide)⟩,
⟨p534261,rename (Reached.transpose (Reached.reflect (rp135462))) (by decide)⟩,
⟨p153462,rename (rp153462) (by decide)⟩,
⟨p513462,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp263415)))) (by decide)⟩,
⟨p531462,rename (Reached.reflect (rp246315)) (by decide)⟩,
⟨p534162,rename (Reached.reflect (rp243615)) (by decide)⟩,
⟨p534612,rename (Reached.transpose (Reached.reflect (rp215463))) (by decide)⟩,
⟨p534621,rename (Reached.transpose (Reached.reflect (rp125463))) (by decide)⟩,
⟨p125436,rename (Reached.transpose (rp125436)) (by decide)⟩,
⟨p215436,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp143265))))) (by decide)⟩,
⟨p251436,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp143625))))) (by decide)⟩,
⟨p254136,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp146325))))) (by decide)⟩,
⟨p254316,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp154362)))) (by decide)⟩,
⟨p254361,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp163452)))) (by decide)⟩,
⟨p152436,rename (Reached.transpose (rp135426)) (by decide)⟩,
⟨p512436,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp143562))))) (by decide)⟩,
⟨p521436,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp143652))))) (by decide)⟩,
⟨p524136,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp146352))))) (by decide)⟩,
⟨p524316,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp164352))))) (by decide)⟩,
⟨p524361,rename (Reached.transpose (Reached.reflect (rp153462))) (by decide)⟩,
⟨p154236,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp145326))))) (by decide)⟩,
⟨p514236,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp145362))))) (by decide)⟩,
⟨p541236,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp145632))))) (by decide)⟩,
⟨p542136,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp146532))))) (by decide)⟩,
⟨p542316,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp164532))))) (by decide)⟩,
⟨p542361,rename (Reached.transpose (Reached.reflect (rp143562))) (by decide)⟩,
⟨p154326,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp154326))))) (by decide)⟩,
⟨p514326,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp154362))))) (by decide)⟩,
⟨p541326,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp154632))))) (by decide)⟩,
⟨p543126,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp156432))))) (by decide)⟩,
⟨p543216,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp165432))))) (by decide)⟩,
⟨p543261,rename (Reached.transpose (Reached.reflect (rp134562))) (by decide)⟩,
⟨p154362,rename (rp154362) (by decide)⟩,
⟨p514362,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp263415)))) (by decide)⟩,
⟨p541362,rename (Reached.reflect (rp236415)) (by decide)⟩,
⟨p543162,rename (Reached.reflect (rp234615)) (by decide)⟩,
⟨p543612,rename (Reached.transpose (Reached.reflect (rp214563))) (by decide)⟩,
⟨p543621,rename (Reached.transpose (Reached.reflect (rp124563))) (by decide)⟩,
⟨p125463,rename (rp125463) (by decide)⟩,
⟨p215463,rename (rp215463) (by decide)⟩,
⟨p251463,rename (rp251463) (by decide)⟩,
⟨p254163,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp254163)))) (by decide)⟩,
⟨p254613,rename (rp254613) (by decide)⟩,
⟨p254631,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp136452)))) (by decide)⟩,
⟨p152463,rename (Reached.transpose (rp136425)) (by decide)⟩,
⟨p512463,rename (Reached.transpose (rp236415)) (by decide)⟩,
⟨p521463,rename (Reached.reflect (rp256314)) (by decide)⟩,
⟨p524163,rename (Reached.reflect (rp253614)) (by decide)⟩,
⟨p524613,rename (Reached.transpose (Reached.reflect (rp251463))) (by decide)⟩,
⟨p524631,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp136425)))) (by decide)⟩,
⟨p154263,rename (Reached.transpose (rp146325)) (by decide)⟩,
⟨p514263,rename (Reached.transpose (rp246315)) (by decide)⟩,
⟨p541263,rename (Reached.reflect (rp236514)) (by decide)⟩,
⟨p542163,rename (Reached.reflect (rp235614)) (by decide)⟩,
⟨p542613,rename (Reached.reflect (rp235164)) (by decide)⟩,
⟨p542631,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp136245)))) (by decide)⟩,
⟨p154623,rename (rp154623) (by decide)⟩,
⟨p514623,rename (Reached.transpose (rp256314)) (by decide)⟩,
⟨p541623,rename (Reached.reflect (rp236154)) (by decide)⟩,
⟨p546123,rename (Reached.reflect (rp231654)) (by decide)⟩,
⟨p546213,rename (Reached.transpose (Reached.reflect (rp231564))) (by decide)⟩,
⟨p546231,rename (Reached.transpose (Reached.reflect (rp132564))) (by decide)⟩,
⟨p154632,rename (rp154632) (by decide)⟩,
⟨p514632,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp236415)))) (by decide)⟩,
⟨p541632,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp236145)))) (by decide)⟩,
⟨p546132,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp231645)))) (by decide)⟩,
⟨p546312,rename (Reached.transpose (Reached.reflect (rp213564))) (by decide)⟩,
⟨p546321,rename (Reached.transpose (Reached.reflect (rp123564))) (by decide)⟩,
⟨p123564,rename (rp123564) (by decide)⟩,
⟨p213564,rename (rp213564) (by decide)⟩,
⟨p231564,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp231564)))) (by decide)⟩,
⟨p235164,rename (rp235164) (by decide)⟩,
⟨p235614,rename (rp235614) (by decide)⟩,
⟨p235641,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp146532)))) (by decide)⟩,
⟨p132564,rename (rp132564) (by decide)⟩,
⟨p312564,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp231645)))) (by decide)⟩,
⟨p321564,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp231654)))) (by decide)⟩,
⟨p325164,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp241653)))) (by decide)⟩,
⟨p325614,rename (Reached.transpose (Reached.reflect (rp256143))) (by decide)⟩,
⟨p325641,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp146523)))) (by decide)⟩,
⟨p135264,rename (rp135264) (by decide)⟩,
⟨p351264,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp251634)))) (by decide)⟩,
⟨p352164,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp251643)))) (by decide)⟩,
⟨p352614,rename (Reached.transpose (Reached.reflect (rp246153))) (by decide)⟩,
⟨p352641,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp146253)))) (by decide)⟩,
⟨p135624,rename (rp135624) (by decide)⟩,
⟨p315624,rename (Reached.transpose (rp251634)) (by decide)⟩,
⟨p356214,rename (Reached.transpose (Reached.reflect (rp236154))) (by decide)⟩,
⟨p356241,rename (Reached.transpose (Reached.reflect (rp136254))) (by decide)⟩,
⟨p135642,rename (rp135642) (by decide)⟩,
⟨p315642,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp246513)))) (by decide)⟩,
⟨p351642,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp246153)))) (by decide)⟩,
⟨p356142,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp241653)))) (by decide)⟩,
⟨p356412,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp214653)))) (by decide)⟩,
⟨p356421,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp124653)))) (by decide)⟩,
⟨p125364,rename (Reached.transpose (rp124635)) (by decide)⟩,
⟨p215364,rename (Reached.transpose (rp214635)) (by decide)⟩,
⟨p253164,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp251463)))) (by decide)⟩,
⟨p253614,rename (rp253614) (by decide)⟩,
⟨p253641,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp146352)))) (by decide)⟩,
⟨p152364,rename (Reached.transpose (rp134625)) (by decide)⟩,
⟨p512364,rename (Reached.transpose (rp234615)) (by decide)⟩,
⟨p521364,rename (Reached.reflect (rp256413)) (by decide)⟩,
⟨p523164,rename (Reached.reflect (rp254613)) (by decide)⟩,
⟨p523614,rename (Reached.transpose (Reached.reflect (rp254163))) (by decide)⟩,
⟨p523641,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp146325)))) (by decide)⟩,
⟨p153264,rename (Reached.transpose (rp143625)) (by decide)⟩,
⟨p513264,rename (Reached.transpose (rp243615)) (by decide)⟩,
⟨p531264,rename (Reached.reflect (rp246513)) (by decide)⟩,
⟨p532164,rename (Reached.reflect (rp245613)) (by decide)⟩,
⟨p532614,rename (Reached.transpose (Reached.reflect (rp245163))) (by decide)⟩,
⟨p532641,rename (Reached.transpose (Reached.reflect (rp145263))) (by decide)⟩,
⟨p153624,rename (Reached.transpose (rp153624)) (by decide)⟩,
⟨p513624,rename (Reached.transpose (rp253614)) (by decide)⟩,
⟨p531624,rename (Reached.reflect (rp246153)) (by decide)⟩,
⟨p536124,rename (Reached.reflect (rp241653)) (by decide)⟩,
⟨p536214,rename (Reached.transpose (Reached.reflect (rp235164))) (by decide)⟩,
⟨p536241,rename (Reached.transpose (Reached.reflect (rp135264))) (by decide)⟩,
⟨p153642,rename (rp153642) (by decide)⟩,
⟨p513642,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp246315)))) (by decide)⟩,
⟨p531642,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp246135)))) (by decide)⟩,
⟨p536412,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp214635)))) (by decide)⟩,
⟨p536421,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp124635)))) (by decide)⟩,
⟨p125634,rename (Reached.transpose (rp125634)) (by decide)⟩,
⟨p215634,rename (Reached.transpose (rp215634)) (by decide)⟩,
⟨p251634,rename (rp251634) (by decide)⟩,
⟨p256134,rename (rp256134) (by decide)⟩,
⟨p256314,rename (rp256314) (by decide)⟩,
⟨p256341,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp143652)))) (by decide)⟩,
⟨p152634,rename (Reached.transpose (rp135624)) (by decide)⟩,
⟨p512634,rename (Reached.transpose (rp235614)) (by decide)⟩,
⟨p521634,rename (Reached.reflect (rp256143)) (by decide)⟩,
⟨p526134,rename (Reached.reflect (rp251643)) (by decide)⟩,
⟨p526314,rename (Reached.reflect (rp251463)) (by decide)⟩,
⟨p526341,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp143625)))) (by decide)⟩,
⟨p156234,rename (Reached.transpose (rp145623)) (by decide)⟩,
⟨p516234,rename (Reached.transpose (rp245613)) (by decide)⟩,
⟨p561234,rename (Reached.reflect (Reached.transpose (rp216543))) (by decide)⟩,
⟨p562134,rename (Reached.reflect (rp215643)) (by decide)⟩,
⟨p562314,rename (Reached.reflect (rp215463)) (by decide)⟩,
⟨p562341,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp143265)))) (by decide)⟩,
⟨p156324,rename (Reached.transpose (rp154623)) (by decide)⟩,
⟨p516324,rename (Reached.transpose (rp254613)) (by decide)⟩,
⟨p561324,rename (Reached.reflect (Reached.transpose (rp216453))) (by decide)⟩,
⟨p563124,rename (Reached.reflect (rp214653)) (by decide)⟩,
⟨p563214,rename (Reached.reflect (rp214563)) (by decide)⟩,
⟨p563241,rename (Reached.transpose (Reached.reflect (rp134265))) (by decide)⟩,
⟨p156342,rename (rp156342) (by decide)⟩,
⟨p516342,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp243615)))) (by decide)⟩,
⟨p561342,rename (Reached.reflect (Reached.transpose (rp215463))) (by decide)⟩,
⟨p563142,rename (Reached.reflect (rp214635)) (by decide)⟩,
⟨p563412,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp214365)))) (by decide)⟩,
⟨p563421,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp124365)))) (by decide)⟩,
⟨p125643,rename (rp125643) (by decide)⟩,
⟨p215643,rename (rp215643) (by decide)⟩,
⟨p251643,rename (rp251643) (by decide)⟩,
⟨p256143,rename (rp256143) (by decide)⟩,
⟨p256413,rename (rp256413) (by decide)⟩,
⟨p256431,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp134652)))) (by decide)⟩,
⟨p152643,rename (Reached.transpose (rp136524)) (by decide)⟩,
⟨p512643,rename (Reached.transpose (rp236514)) (by decide)⟩,
⟨p521643,rename (Reached.reflect (rp256134)) (by decide)⟩,
⟨p526143,rename (Reached.reflect (rp251634)) (by decide)⟩,
⟨p526431,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp134625)))) (by decide)⟩,
⟨p156243,rename (Reached.transpose (rp146523)) (by decide)⟩,
⟨p516243,rename (Reached.transpose (rp246513)) (by decide)⟩,
⟨p561243,rename (Reached.reflect (Reached.transpose (rp215643))) (by decide)⟩,
⟨p562143,rename (Reached.reflect (Reached.transpose (rp215634))) (by decide)⟩,
⟨p562413,rename (Reached.reflect (Reached.transpose (rp214635))) (by decide)⟩,
⟨p562431,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp134265)))) (by decide)⟩,
⟨p156423,rename (Reached.transpose (rp156423)) (by decide)⟩,
⟨p516423,rename (Reached.transpose (rp256413)) (by decide)⟩,
⟨p561423,rename (Reached.reflect (Reached.transpose (rp214653))) (by decide)⟩,
⟨p564123,rename (Reached.reflect (Reached.transpose (rp213654))) (by decide)⟩,
⟨p564213,rename (Reached.reflect (rp213564)) (by decide)⟩,
⟨p564231,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp132465)))) (by decide)⟩,
⟨p156432,rename (rp156432) (by decide)⟩,
⟨p516432,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp234615)))) (by decide)⟩,
⟨p561432,rename (Reached.reflect (Reached.transpose (rp214563))) (by decide)⟩,
⟨p564132,rename (Reached.reflect (Reached.transpose (rp213564))) (by decide)⟩,
⟨p564312,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp213465)))) (by decide)⟩,
⟨p564321,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp123465)))) (by decide)⟩,
⟨p123465,rename (Reached.transpose (rp123465)) (by decide)⟩,
⟨p213465,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp213465))))) (by decide)⟩,
⟨p231465,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp213564)))) (by decide)⟩,
⟨p234165,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp214563)))) (by decide)⟩,
⟨p234615,rename (rp234615) (by decide)⟩,
⟨p234651,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp156432)))) (by decide)⟩,
⟨p132465,rename (Reached.transpose (rp132465)) (by decide)⟩,
⟨p312465,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp213564))))) (by decide)⟩,
⟨p321465,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp213654))))) (by decide)⟩,
⟨p324165,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp214653)))) (by decide)⟩,
⟨p324615,rename (Reached.transpose (Reached.reflect (rp256413))) (by decide)⟩,
⟨p324651,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp156423)))) (by decide)⟩,
⟨p134265,rename (rp134265) (by decide)⟩,
⟨p314265,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp214635)))) (by decide)⟩,
⟨p341265,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp215634))))) (by decide)⟩,
⟨p342165,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp215643)))) (by decide)⟩,
⟨p342615,rename (Reached.transpose (Reached.reflect (rp246513))) (by decide)⟩,
⟨p342651,rename (Reached.transpose (Reached.reflect (rp146523))) (by decide)⟩,
⟨p134625,rename (rp134625) (by decide)⟩,
⟨p341625,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp251634))))) (by decide)⟩,
⟨p346125,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp256134))))) (by decide)⟩,
⟨p346215,rename (Reached.transpose (Reached.reflect (rp236514))) (by decide)⟩,
⟨p346251,rename (Reached.transpose (Reached.reflect (rp136524))) (by decide)⟩,
⟨p134652,rename (rp134652) (by decide)⟩,
⟨p314652,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp256413)))) (by decide)⟩,
⟨p341652,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp256143)))) (by decide)⟩,
⟨p346152,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp251643)))) (by decide)⟩,
⟨p346512,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp215643)))) (by decide)⟩,
⟨p346521,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp125643)))) (by decide)⟩,
⟨p124365,rename (Reached.transpose (rp124365)) (by decide)⟩,
⟨p214365,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp214365))))) (by decide)⟩,
⟨p241365,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp214635))))) (by decide)⟩,
⟨p243165,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp215463)))) (by decide)⟩,
⟨p243615,rename (rp243615) (by decide)⟩,
⟨p243651,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp156342)))) (by decide)⟩,
⟨p142365,rename (Reached.transpose (rp134265)) (by decide)⟩,
⟨p412365,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp214563))))) (by decide)⟩,
⟨p421365,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp214653))))) (by decide)⟩,
⟨p423165,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp216453))))) (by decide)⟩,
⟨p423615,rename (Reached.transpose (Reached.reflect (rp254613))) (by decide)⟩,
⟨p423651,rename (Reached.transpose (Reached.reflect (rp154623))) (by decide)⟩,
⟨p143265,rename (Reached.transpose (rp143265)) (by decide)⟩,
⟨p413265,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp215463))))) (by decide)⟩,
⟨p431265,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp215643))))) (by decide)⟩,
⟨p432165,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp216543))))) (by decide)⟩,
⟨p432615,rename (Reached.transpose (Reached.reflect (rp245613))) (by decide)⟩,
⟨p432651,rename (Reached.transpose (Reached.reflect (rp145623))) (by decide)⟩,
⟨p143625,rename (rp143625) (by decide)⟩,
⟨p413625,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp251463))))) (by decide)⟩,
⟨p431625,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp251643))))) (by decide)⟩,
⟨p436125,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp256143))))) (by decide)⟩,
⟨p436215,rename (Reached.transpose (Reached.reflect (rp235614))) (by decide)⟩,
⟨p436251,rename (Reached.transpose (Reached.reflect (rp135624))) (by decide)⟩,
⟨p143652,rename (rp143652) (by decide)⟩,
⟨p413652,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp256314)))) (by decide)⟩,
⟨p431652,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp256134)))) (by decide)⟩,
⟨p436152,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp251634)))) (by decide)⟩,
⟨p436512,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp215634)))) (by decide)⟩,
⟨p436521,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp125634)))) (by decide)⟩,
⟨p124635,rename (rp124635) (by decide)⟩,
⟨p214635,rename (rp214635) (by decide)⟩,
⟨p246135,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp246135))))) (by decide)⟩,
⟨p246315,rename (rp246315) (by decide)⟩,
⟨p246351,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp153642)))) (by decide)⟩,
⟨p142635,rename (Reached.transpose (rp135264)) (by decide)⟩,
⟨p412635,rename (Reached.transpose (rp235164)) (by decide)⟩,
⟨p421635,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp241653))))) (by decide)⟩,
⟨p426135,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp246153))))) (by decide)⟩,
⟨p426315,rename (Reached.transpose (Reached.reflect (rp253614))) (by decide)⟩,
⟨p426351,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp153624)))) (by decide)⟩,
⟨p146235,rename (Reached.transpose (rp145263)) (by decide)⟩,
⟨p416235,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp245163))))) (by decide)⟩,
⟨p461235,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp245613))))) (by decide)⟩,
⟨p462135,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp246513))))) (by decide)⟩,
⟨p462315,rename (Reached.transpose (Reached.reflect (rp243615))) (by decide)⟩,
⟨p462351,rename (Reached.transpose (Reached.reflect (rp143625))) (by decide)⟩,
⟨p146325,rename (rp146325) (by decide)⟩,
⟨p416325,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp254163))))) (by decide)⟩,
⟨p461325,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp254613))))) (by decide)⟩,
⟨p463125,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp256413))))) (by decide)⟩,
⟨p463215,rename (Reached.transpose (Reached.reflect (rp234615))) (by decide)⟩,
⟨p463251,rename (Reached.transpose (Reached.reflect (rp134625))) (by decide)⟩,
⟨p146352,rename (rp146352) (by decide)⟩,
⟨p416352,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp253614)))) (by decide)⟩,
⟨p461352,rename (Reached.reflect (Reached.transpose (rp251463))) (by decide)⟩,
⟨p463512,rename (Reached.transpose (Reached.reflect (rp214635))) (by decide)⟩,
⟨p463521,rename (Reached.transpose (Reached.reflect (rp124635))) (by decide)⟩,
⟨p124653,rename (rp124653) (by decide)⟩,
⟨p214653,rename (rp214653) (by decide)⟩,
⟨p241653,rename (rp241653) (by decide)⟩,
⟨p246153,rename (rp246153) (by decide)⟩,
⟨p246513,rename (rp246513) (by decide)⟩,
⟨p246531,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp135642)))) (by decide)⟩,
⟨p142653,rename (Reached.transpose (rp136254)) (by decide)⟩,
⟨p412653,rename (Reached.transpose (rp236154)) (by decide)⟩,
⟨p426513,rename (Reached.transpose (Reached.reflect (rp251634))) (by decide)⟩,
⟨p426531,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp135624)))) (by decide)⟩,
⟨p146253,rename (Reached.transpose (rp146253)) (by decide)⟩,
⟨p416253,rename (Reached.transpose (rp246153)) (by decide)⟩,
⟨p461253,rename (Reached.reflect (Reached.transpose (rp251643))) (by decide)⟩,
⟨p462153,rename (Reached.reflect (Reached.transpose (rp251634))) (by decide)⟩,
⟨p462531,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp135264)))) (by decide)⟩,
⟨p146523,rename (rp146523) (by decide)⟩,
⟨p416523,rename (Reached.transpose (rp256143)) (by decide)⟩,
⟨p461523,rename (Reached.reflect (Reached.transpose (rp241653))) (by decide)⟩,
⟨p465123,rename (Reached.reflect (Reached.transpose (rp231654))) (by decide)⟩,
⟨p465213,rename (Reached.reflect (Reached.transpose (rp231645))) (by decide)⟩,
⟨p465231,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp132564)))) (by decide)⟩,
⟨p146532,rename (rp146532) (by decide)⟩,
⟨p416532,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp235614)))) (by decide)⟩,
⟨p461532,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp235164)))) (by decide)⟩,
⟨p465132,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp231564)))) (by decide)⟩,
⟨p465312,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp213564)))) (by decide)⟩,
⟨p465321,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp123564)))) (by decide)⟩,
⟨p123645,rename (Reached.transpose (rp123564)) (by decide)⟩,
⟨p213645,rename (Reached.transpose (rp213564)) (by decide)⟩,
⟨p231645,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp231645))))) (by decide)⟩,
⟨p236145,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp236145))))) (by decide)⟩,
⟨p236415,rename (rp236415) (by decide)⟩,
⟨p236451,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp154632)))) (by decide)⟩,
⟨p132645,rename (Reached.transpose (rp132564)) (by decide)⟩,
⟨p312645,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp231564))))) (by decide)⟩,
⟨p321645,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp231654))))) (by decide)⟩,
⟨p326145,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp236154))))) (by decide)⟩,
⟨p326415,rename (Reached.transpose (Reached.reflect (rp256314))) (by decide)⟩,
⟨p326451,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp154623)))) (by decide)⟩,
⟨p136245,rename (rp136245) (by decide)⟩,
⟨p316245,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp235164))))) (by decide)⟩,
⟨p361245,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp235614))))) (by decide)⟩,
⟨p362145,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp236514))))) (by decide)⟩,
⟨p362415,rename (Reached.transpose (Reached.reflect (rp246315))) (by decide)⟩,
⟨p362451,rename (Reached.transpose (Reached.reflect (rp146325))) (by decide)⟩,
⟨p136425,rename (rp136425) (by decide)⟩,
⟨p316425,rename (Reached.transpose (rp251463)) (by decide)⟩,
⟨p361425,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp253614))))) (by decide)⟩,
⟨p364125,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp256314))))) (by decide)⟩,
⟨p364215,rename (Reached.transpose (Reached.reflect (rp236415))) (by decide)⟩,
⟨p364251,rename (Reached.transpose (Reached.reflect (rp136425))) (by decide)⟩,
⟨p136452,rename (rp136452) (by decide)⟩,
⟨p316452,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp254613)))) (by decide)⟩,
⟨p361452,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp254163)))) (by decide)⟩,
⟨p364152,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp251463)))) (by decide)⟩,
⟨p364512,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp215463)))) (by decide)⟩,
⟨p364521,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp125463)))) (by decide)⟩,
⟨p126345,rename (Reached.transpose (rp124563)) (by decide)⟩,
⟨p216345,rename (Reached.transpose (rp214563)) (by decide)⟩,
⟨p261345,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp234615))))) (by decide)⟩,
⟨p263145,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp236415))))) (by decide)⟩,
⟨p263415,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp263415))))) (by decide)⟩,
⟨p263451,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp154362)))) (by decide)⟩,
⟨p162345,rename (Reached.transpose (rp134562)) (by decide)⟩,
⟨p612345,rename (Reached.reflect (Reached.transpose (rp165432))) (by decide)⟩,
⟨p621345,rename (Reached.reflect (rp156432)) (by decide)⟩,
⟨p623145,rename (Reached.reflect (rp154632)) (by decide)⟩,
⟨p623415,rename (Reached.reflect (rp154362)) (by decide)⟩,
⟨p623451,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp154326)))) (by decide)⟩,
⟨p163245,rename (Reached.transpose (rp143562)) (by decide)⟩,
⟨p613245,rename (Reached.reflect (rp164532)) (by decide)⟩,
⟨p631245,rename (Reached.reflect (rp146532)) (by decide)⟩,
⟨p632145,rename (Reached.reflect (rp145632)) (by decide)⟩,
⟨p632415,rename (Reached.reflect (rp145362)) (by decide)⟩,
⟨p632451,rename (Reached.transpose (Reached.reflect (rp145326))) (by decide)⟩,
⟨p163425,rename (Reached.transpose (rp153462)) (by decide)⟩,
⟨p613425,rename (Reached.reflect (Reached.transpose (rp164352))) (by decide)⟩,
⟨p631425,rename (Reached.reflect (rp146352)) (by decide)⟩,
⟨p634125,rename (Reached.reflect (rp143652)) (by decide)⟩,
⟨p634215,rename (Reached.reflect (rp143562)) (by decide)⟩,
⟨p634251,rename (Reached.transpose (Reached.reflect (rp135426))) (by decide)⟩,
⟨p163452,rename (Reached.transpose (rp163452)) (by decide)⟩,
⟨p613452,rename (Reached.reflect (Reached.transpose (rp154362))) (by decide)⟩,
⟨p631452,rename (Reached.reflect (rp146325)) (by decide)⟩,
⟨p634152,rename (Reached.reflect (rp143625)) (by decide)⟩,
⟨p634512,rename (Reached.reflect (Reached.transpose (rp143265))) (by decide)⟩,
⟨p634521,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp125436)))) (by decide)⟩,
⟨p126435,rename (Reached.transpose (rp125463)) (by decide)⟩,
⟨p216435,rename (Reached.transpose (rp215463)) (by decide)⟩,
⟨p261435,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp243615))))) (by decide)⟩,
⟨p264135,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp246315))))) (by decide)⟩,
⟨p264315,rename (Reached.reflect (Reached.transpose (rp263415))) (by decide)⟩,
⟨p264351,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp153462)))) (by decide)⟩,
⟨p162435,rename (Reached.transpose (rp135462)) (by decide)⟩,
⟨p612435,rename (Reached.reflect (Reached.transpose (rp164532))) (by decide)⟩,
⟨p621435,rename (Reached.reflect (rp156342)) (by decide)⟩,
⟨p624135,rename (Reached.reflect (rp153642)) (by decide)⟩,
⟨p624315,rename (Reached.reflect (rp153462)) (by decide)⟩,
⟨p624351,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp153426)))) (by decide)⟩,
⟨p164235,rename (Reached.transpose (rp145362)) (by decide)⟩,
⟨p614235,rename (Reached.reflect (Reached.transpose (rp163542))) (by decide)⟩,
⟨p641235,rename (Reached.reflect (rp136542)) (by decide)⟩,
⟨p642135,rename (Reached.reflect (rp135642)) (by decide)⟩,
⟨p642315,rename (Reached.reflect (rp135462)) (by decide)⟩,
⟨p642351,rename (Reached.reflect (rp135426)) (by decide)⟩,
⟨p164325,rename (Reached.transpose (rp154362)) (by decide)⟩,
⟨p614325,rename (Reached.reflect (Reached.transpose (rp163452))) (by decide)⟩,
⟨p641325,rename (Reached.reflect (rp136452)) (by decide)⟩,
⟨p643125,rename (Reached.reflect (rp134652)) (by decide)⟩,
⟨p643215,rename (Reached.reflect (rp134562)) (by decide)⟩,
⟨p643251,rename (Reached.transpose (Reached.reflect (rp134526))) (by decide)⟩,
⟨p164352,rename (Reached.transpose (rp164352)) (by decide)⟩,
⟨p614352,rename (Reached.reflect (Reached.transpose (rp153462))) (by decide)⟩,
⟨p641352,rename (Reached.reflect (rp136425)) (by decide)⟩,
⟨p643152,rename (Reached.reflect (rp134625)) (by decide)⟩,
⟨p643512,rename (Reached.reflect (rp134265)) (by decide)⟩,
⟨p643521,rename (Reached.transpose (Reached.reflect (rp124536))) (by decide)⟩,
⟨p126453,rename (Reached.transpose (rp126453)) (by decide)⟩,
⟨p216453,rename (Reached.transpose (rp216453)) (by decide)⟩,
⟨p261453,rename (Reached.reflect (Reached.transpose (rp254613))) (by decide)⟩,
⟨p264153,rename (Reached.reflect (Reached.transpose (rp253614))) (by decide)⟩,
⟨p264513,rename (Reached.reflect (Reached.transpose (rp243615))) (by decide)⟩,
⟨p264531,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp135462)))) (by decide)⟩,
⟨p162453,rename (Reached.transpose (rp136452)) (by decide)⟩,
⟨p612453,rename (Reached.reflect (Reached.transpose (rp154632))) (by decide)⟩,
⟨p621453,rename (Reached.reflect (Reached.transpose (rp154623))) (by decide)⟩,
⟨p624153,rename (Reached.reflect (Reached.transpose (rp153624))) (by decide)⟩,
⟨p624513,rename (Reached.reflect (Reached.transpose (rp143625))) (by decide)⟩,
⟨p624531,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp135426)))) (by decide)⟩,
⟨p164253,rename (Reached.transpose (rp146352)) (by decide)⟩,
⟨p614253,rename (Reached.reflect (Reached.transpose (rp153642))) (by decide)⟩,
⟨p641253,rename (Reached.reflect (rp136524)) (by decide)⟩,
⟨p642153,rename (Reached.reflect (rp135624)) (by decide)⟩,
⟨p642513,rename (Reached.reflect (rp135264)) (by decide)⟩,
⟨p642531,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp135246)))) (by decide)⟩,
⟨p164523,rename (Reached.transpose (rp156342)) (by decide)⟩,
⟨p614523,rename (Reached.reflect (Reached.transpose (rp143652))) (by decide)⟩,
⟨p641523,rename (Reached.reflect (rp136254)) (by decide)⟩,
⟨p645123,rename (Reached.reflect (Reached.transpose (rp132654))) (by decide)⟩,
⟨p645213,rename (Reached.reflect (rp132564)) (by decide)⟩,
⟨p645231,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp132546)))) (by decide)⟩,
⟨p164532,rename (rp164532) (by decide)⟩,
⟨p614532,rename (Reached.reflect (Reached.transpose (rp143562))) (by decide)⟩,
⟨p641532,rename (Reached.reflect (rp136245)) (by decide)⟩,
⟨p645132,rename (Reached.reflect (Reached.transpose (rp132564))) (by decide)⟩,
⟨p645312,rename (Reached.reflect (Reached.transpose (rp132465))) (by decide)⟩,
⟨p645321,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp123546)))) (by decide)⟩,
⟨p123654,rename (Reached.transpose (rp123654)) (by decide)⟩,
⟨p213654,rename (Reached.transpose (rp213654)) (by decide)⟩,
⟨p231654,rename (rp231654) (by decide)⟩,
⟨p236154,rename (rp236154) (by decide)⟩,
⟨p236514,rename (rp236514) (by decide)⟩,
⟨p236541,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp145632)))) (by decide)⟩,
⟨p132654,rename (Reached.transpose (rp132654)) (by decide)⟩,
⟨p312654,rename (Reached.transpose (rp231654)) (by decide)⟩,
⟨p321654,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp321654))))) (by decide)⟩,
⟨p326514,rename (Reached.transpose (Reached.reflect (rp256134))) (by decide)⟩,
⟨p326541,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp145623)))) (by decide)⟩,
⟨p136254,rename (rp136254) (by decide)⟩,
⟨p316254,rename (Reached.transpose (rp241653)) (by decide)⟩,
⟨p361254,rename (Reached.reflect (Reached.transpose (rp256143))) (by decide)⟩,
⟨p362154,rename (Reached.reflect (Reached.transpose (rp256134))) (by decide)⟩,
⟨p362514,rename (Reached.reflect (Reached.transpose (rp246135))) (by decide)⟩,
⟨p362541,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp145263)))) (by decide)⟩,
⟨p136524,rename (rp136524) (by decide)⟩,
⟨p316524,rename (Reached.transpose (rp251643)) (by decide)⟩,
⟨p361524,rename (Reached.reflect (Reached.transpose (rp246153))) (by decide)⟩,
⟨p365124,rename (Reached.reflect (Reached.transpose (rp236154))) (by decide)⟩,
⟨p365214,rename (Reached.reflect (Reached.transpose (rp236145))) (by decide)⟩,
⟨p365241,rename (Reached.transpose (Reached.reflect (rp136245))) (by decide)⟩,
⟨p136542,rename (rp136542) (by decide)⟩,
⟨p316542,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp245613)))) (by decide)⟩,
⟨p361542,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp245163)))) (by decide)⟩,
⟨p365142,rename (Reached.reflect (Reached.transpose (rp235164))) (by decide)⟩,
⟨p365412,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp214563)))) (by decide)⟩,
⟨p365421,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp124563)))) (by decide)⟩,
⟨p126354,rename (Reached.transpose (rp124653)) (by decide)⟩,
⟨p216354,rename (Reached.transpose (rp214653)) (by decide)⟩,
⟨p261354,rename (Reached.reflect (Reached.transpose (rp256413))) (by decide)⟩,
⟨p263154,rename (Reached.reflect (Reached.transpose (rp256314))) (by decide)⟩,
⟨p263514,rename (Reached.reflect (Reached.transpose (rp246315))) (by decide)⟩,
⟨p263541,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp145362)))) (by decide)⟩,
⟨p162354,rename (Reached.transpose (rp134652)) (by decide)⟩,
⟨p612354,rename (Reached.reflect (Reached.transpose (rp156432))) (by decide)⟩,
⟨p621354,rename (Reached.reflect (Reached.transpose (rp156423))) (by decide)⟩,
⟨p623154,rename (Reached.reflect (rp154623)) (by decide)⟩,
⟨p623514,rename (Reached.reflect (Reached.transpose (rp146325))) (by decide)⟩,
⟨p623541,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp145326)))) (by decide)⟩,
⟨p163254,rename (Reached.transpose (rp143652)) (by decide)⟩,
⟨p613254,rename (Reached.reflect (Reached.transpose (rp156342))) (by decide)⟩,
⟨p631254,rename (Reached.reflect (rp146523)) (by decide)⟩,
⟨p632154,rename (Reached.reflect (rp145623)) (by decide)⟩,
⟨p632514,rename (Reached.reflect (rp145263)) (by decide)⟩,
⟨p632541,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp145236)))) (by decide)⟩,
⟨p163524,rename (Reached.transpose (rp153642)) (by decide)⟩,
⟨p613524,rename (Reached.reflect (Reached.transpose (rp146352))) (by decide)⟩,
⟨p631524,rename (Reached.reflect (Reached.transpose (rp146253))) (by decide)⟩,
⟨p635124,rename (Reached.reflect (Reached.transpose (rp136254))) (by decide)⟩,
⟨p635214,rename (Reached.reflect (Reached.transpose (rp136245))) (by decide)⟩,
⟨p635241,rename (Reached.reflect (Reached.transpose (rp135246))) (by decide)⟩,
⟨p163542,rename (Reached.transpose (rp163542)) (by decide)⟩,
⟨p613542,rename (Reached.reflect (Reached.transpose (rp145362))) (by decide)⟩,
⟨p631542,rename (Reached.reflect (Reached.transpose (rp145263))) (by decide)⟩,
⟨p635142,rename (Reached.reflect (Reached.transpose (rp135264))) (by decide)⟩,
⟨p635412,rename (Reached.reflect (Reached.transpose (rp134265))) (by decide)⟩,
⟨p635421,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp124536)))) (by decide)⟩,
⟨p126534,rename (Reached.transpose (rp125643)) (by decide)⟩,
⟨p216534,rename (Reached.transpose (rp215643)) (by decide)⟩,
⟨p261534,rename (Reached.reflect (Reached.transpose (rp246513))) (by decide)⟩,
⟨p265134,rename (Reached.reflect (Reached.transpose (rp236514))) (by decide)⟩,
⟨p265314,rename (Reached.reflect (Reached.transpose (rp236415))) (by decide)⟩,
⟨p265341,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp143562)))) (by decide)⟩,
⟨p162534,rename (Reached.transpose (rp135642)) (by decide)⟩,
⟨p612534,rename (Reached.reflect (Reached.transpose (rp146532))) (by decide)⟩,
⟨p621534,rename (Reached.reflect (Reached.transpose (rp146523))) (by decide)⟩,
⟨p625134,rename (Reached.reflect (Reached.transpose (rp136524))) (by decide)⟩,
⟨p625314,rename (Reached.reflect (Reached.transpose (rp136425))) (by decide)⟩,
⟨p625341,rename (Reached.reflect (Reached.transpose (rp135426))) (by decide)⟩,
⟨p165234,rename (Reached.transpose (rp145632)) (by decide)⟩,
⟨p615234,rename (Reached.reflect (Reached.transpose (rp136542))) (by decide)⟩,
⟨p651234,rename (Reached.reflect (Reached.transpose (rp126543))) (by decide)⟩,
⟨p652134,rename (Reached.reflect (rp125643)) (by decide)⟩,
⟨p652314,rename (Reached.reflect (rp125463)) (by decide)⟩,
⟨p652341,rename (Reached.reflect (Reached.transpose (rp125436))) (by decide)⟩,
⟨p165324,rename (Reached.transpose (rp154632)) (by decide)⟩,
⟨p615324,rename (Reached.reflect (Reached.transpose (rp136452))) (by decide)⟩,
⟨p651324,rename (Reached.reflect (Reached.transpose (rp126453))) (by decide)⟩,
⟨p653124,rename (Reached.reflect (rp124653)) (by decide)⟩,
⟨p653214,rename (Reached.reflect (rp124563)) (by decide)⟩,
⟨p653241,rename (Reached.reflect (rp124536)) (by decide)⟩,
⟨p165342,rename (Reached.transpose (rp164532)) (by decide)⟩,
⟨p615342,rename (Reached.reflect (Reached.transpose (rp135462))) (by decide)⟩,
⟨p651342,rename (Reached.reflect (Reached.transpose (rp125463))) (by decide)⟩,
⟨p653142,rename (Reached.reflect (rp124635)) (by decide)⟩,
⟨p653412,rename (Reached.reflect (Reached.transpose (rp124365))) (by decide)⟩,
⟨p653421,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp124356)))) (by decide)⟩,
⟨p126543,rename (Reached.transpose (rp126543)) (by decide)⟩,
⟨p216543,rename (Reached.transpose (rp216543)) (by decide)⟩,
⟨p261543,rename (Reached.reflect (Reached.transpose (rp245613))) (by decide)⟩,
⟨p265143,rename (Reached.reflect (Reached.transpose (rp235614))) (by decide)⟩,
⟨p265413,rename (Reached.reflect (Reached.transpose (rp234615))) (by decide)⟩,
⟨p265431,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp134562)))) (by decide)⟩,
⟨p162543,rename (Reached.transpose (rp136542)) (by decide)⟩,
⟨p612543,rename (Reached.reflect (Reached.transpose (rp145632))) (by decide)⟩,
⟨p621543,rename (Reached.reflect (Reached.transpose (rp145623))) (by decide)⟩,
⟨p625143,rename (Reached.reflect (Reached.transpose (rp135624))) (by decide)⟩,
⟨p625413,rename (Reached.reflect (Reached.transpose (rp134625))) (by decide)⟩,
⟨p625431,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp134526)))) (by decide)⟩,
⟨p165243,rename (Reached.transpose (rp146532)) (by decide)⟩,
⟨p615243,rename (Reached.reflect (Reached.transpose (rp135642))) (by decide)⟩,
⟨p651243,rename (Reached.reflect (Reached.transpose (rp125643))) (by decide)⟩,
⟨p652143,rename (Reached.reflect (Reached.transpose (rp125634))) (by decide)⟩,
⟨p652413,rename (Reached.reflect (Reached.transpose (rp124635))) (by decide)⟩,
⟨p652431,rename (Reached.reflect (Reached.transpose (rp124536))) (by decide)⟩,
⟨p165423,rename (Reached.transpose (rp156432)) (by decide)⟩,
⟨p615423,rename (Reached.reflect (Reached.transpose (rp134652))) (by decide)⟩,
⟨p651423,rename (Reached.reflect (Reached.transpose (rp124653))) (by decide)⟩,
⟨p654123,rename (Reached.reflect (Reached.transpose (rp123654))) (by decide)⟩,
⟨p654213,rename (Reached.reflect (rp123564)) (by decide)⟩,
⟨p654231,rename (Reached.reflect (Reached.transpose (rp123546))) (by decide)⟩,
⟨p165432,rename (Reached.transpose (rp165432)) (by decide)⟩,
⟨p615432,rename (Reached.reflect (Reached.transpose (rp134562))) (by decide)⟩,
⟨p651432,rename (Reached.reflect (Reached.transpose (rp124563))) (by decide)⟩,
⟨p654132,rename (Reached.reflect (Reached.transpose (rp123564))) (by decide)⟩,
⟨p654312,rename (Reached.reflect (Reached.transpose (rp123465))) (by decide)⟩,
⟨p654321,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp123456)))) (by decide)⟩
]

def excluded6 : List (List ℕ) := [[1, 3, 0, 5, 2, 4],[1, 4, 0, 2, 5, 3],[2, 0, 3, 5, 1, 4],[2, 0, 4, 1, 5, 3],[2, 1, 5, 0, 4, 3],[2, 4, 0, 5, 1, 3],[2, 4, 5, 0, 1, 3],[3, 1, 0, 5, 4, 2],[3, 1, 5, 0, 4, 2],[3, 4, 0, 5, 1, 2],[3, 5, 1, 4, 0, 2],[3, 5, 2, 0, 4, 1],[4, 1, 5, 3, 0, 2],[4, 2, 5, 0, 3, 1]]

theorem length6 (τ : Perm (Fin 6)) (h : word τ ∉ excluded6) : Reached τ := by
  have ok : table.map (fun p => word p.1) = ((List.range 6).permutations').filter (fun w => !(excluded6.contains w)) := by decide
  have mem : word τ ∈ table.map (fun p => word p.1) := by
    rw [ok]; exact List.mem_filter.mpr ⟨List.mem_permutations'.mpr (word_perm τ), by simpa using h⟩
  obtain ⟨p,_,eq⟩ := List.mem_map.mp mem
  exact rename p.2 eq
#print axioms length6
end PermanentMod.Frame41.Cert
