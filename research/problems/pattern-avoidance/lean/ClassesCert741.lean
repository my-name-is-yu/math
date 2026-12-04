import ClassesRead41
namespace PermanentMod.Frame41.Cert
open Equiv
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
private def p321 : Perm (Fin 3) := mkPerm (![2,1,0]) (![2,1,0]) (by decide) (by decide)

private theorem rp321 : Reached p321 := rename .triple (by decide)

private def p1432 : Perm (Fin 4) := mkPerm (![0,3,2,1]) (![0,3,2,1]) (by decide) (by decide)

private def p1432765 : Perm (Fin 7) := mkPerm (![0,3,2,1,6,5,4]) (![0,3,2,1,6,5,4]) (by decide) (by decide)

private theorem rp1432765 : Reached p1432765 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1432⟩ : Frame 4) (rp321)) (by decide)

private def p346125 : Perm (Fin 6) := mkPerm (![2,3,5,0,1,4]) (![3,4,0,1,5,2]) (by decide) (by decide)

private def p3412 : Perm (Fin 4) := mkPerm (![2,3,0,1]) (![2,3,0,1]) (by decide) (by decide)

private theorem rp346125 : Reached p346125 := .spiral (η:=p3412) (by unfold Classes39.Spiral.forbidden; decide) ⟨![0,1,3,4],by decide,by decide⟩ ⟨![(3,1),(3,2),(2,2),(4,1),(4,0),(5,0)],by decide,by decide⟩

private def p1 : Perm (Fin 1) := mkPerm (![0]) (![0]) (by decide) (by decide)

private def p1437625 : Perm (Fin 7) := mkPerm (![0,3,2,6,5,1,4]) (![0,5,2,1,6,4,3]) (by decide) (by decide)

private theorem rp1437625 : Reached p1437625 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.reflect (Reached.transpose (rp346125)))) (by decide)

private def p1473265 : Perm (Fin 7) := mkPerm (![0,3,6,2,1,5,4]) (![0,4,3,1,6,5,2]) (by decide) (by decide)

private theorem rp1473265 : Reached p1473265 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.transpose (Reached.reflect (rp346125)))) (by decide)

private def p246135 : Perm (Fin 6) := mkPerm (![1,3,5,0,2,4]) (![3,0,4,1,5,2]) (by decide) (by decide)

private theorem rp246135 : Reached p246135 := .spiral (η:=p3412) (by unfold Classes39.Spiral.forbidden; decide) ⟨![1,2,3,4],by decide,by decide⟩ ⟨![(3,0),(2,1),(2,0),(0,2),(1,2),(1,1)],by decide,by decide⟩

private def p1473625 : Perm (Fin 7) := mkPerm (![0,3,6,2,5,1,4]) (![0,5,3,1,6,4,2]) (by decide) (by decide)

private theorem rp1473625 : Reached p1473625 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (Reached.transpose (Reached.reflect (rp246135)))) (by decide)

private def p426513 : Perm (Fin 6) := mkPerm (![3,1,5,4,0,2]) (![4,1,5,0,3,2]) (by decide) (by decide)

private theorem rp426513 : Reached p426513 := .tiles ⟨0,1,4,by decide⟩ ⟨fun x => decide (x=(5,1)),![((5,0),0),((4,0),0),((5,1),0),((5,1),1),((4,1),0),((4,2),0)],by decide,by decide⟩

private def p1537624 : Perm (Fin 7) := mkPerm (![0,4,2,6,5,1,3]) (![0,5,2,6,1,4,3]) (by decide) (by decide)

private theorem rp1537624 : Reached p1537624 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (rp426513)) (by decide)

private def p1542763 : Perm (Fin 7) := mkPerm (![0,4,3,1,6,5,2]) (![0,3,6,2,1,5,4]) (by decide) (by decide)

private def p436152 : Perm (Fin 6) := mkPerm (![3,2,5,0,4,1]) (![3,5,1,0,4,2]) (by decide) (by decide)

private theorem rp436152 : Reached p436152 := .tiles ⟨2,4,5,by decide⟩ ⟨fun x => decide (x=(1,1)),![((1,1),0),((1,1),1),((1,2),0),((0,2),0),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p1547263 : Perm (Fin 7) := mkPerm (![0,4,3,6,1,5,2]) (![0,4,6,2,1,5,3]) (by decide) (by decide)

private theorem rp1547263 : Reached p1547263 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨1,by decide⟩,p1⟩ : Frame 1) (rp436152)) (by decide)

private def p2143 : Perm (Fin 4) := mkPerm (![1,0,3,2]) (![1,0,3,2]) (by decide) (by decide)

private theorem rp2143 : Reached p2143 := rename .pairs (by decide)

private def p123 : Perm (Fin 3) := mkPerm (![0,1,2]) (![0,1,2]) (by decide) (by decide)

private def p1547623 : Perm (Fin 7) := mkPerm (![0,4,3,6,5,1,2]) (![0,5,6,2,1,4,3]) (by decide) (by decide)

private theorem rp1547623 : Reached p1547623 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨3,by decide⟩,p123⟩ : Frame 3) (rp2143)) (by decide)

private def p1573264 : Perm (Fin 7) := mkPerm (![0,4,6,2,1,5,3]) (![0,4,3,6,1,5,2]) (by decide) (by decide)

private def p3142 : Perm (Fin 4) := mkPerm (![2,0,3,1]) (![1,3,0,2]) (by decide) (by decide)

private theorem rp3142 : Reached p3142 := .spiral (η:=p3142) (by unfold Classes39.Spiral.forbidden; decide) ⟨![0,1,2,3],by decide,by decide⟩ ⟨![(3,1),(4,1),(5,1),(4,0)],by decide,by decide⟩

private def p1574623 : Perm (Fin 7) := mkPerm (![0,4,6,3,5,1,2]) (![0,5,6,3,1,4,2]) (by decide) (by decide)

private theorem rp1574623 : Reached p1574623 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨3,by decide⟩,p123⟩ : Frame 3) (Reached.reflect (rp3142))) (by decide)

private def p1632754 : Perm (Fin 7) := mkPerm (![0,5,2,1,6,4,3]) (![0,3,2,6,5,1,4]) (by decide) (by decide)

private def p1637254 : Perm (Fin 7) := mkPerm (![0,5,2,6,1,4,3]) (![0,4,2,6,5,1,3]) (by decide) (by decide)

private def p1642753 : Perm (Fin 7) := mkPerm (![0,5,3,1,6,4,2]) (![0,3,6,2,5,1,4]) (by decide) (by decide)

private def p1647523 : Perm (Fin 7) := mkPerm (![0,5,3,6,4,1,2]) (![0,5,6,2,4,1,3]) (by decide) (by decide)

private theorem rp1647523 : Reached p1647523 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨3,by decide⟩,p123⟩ : Frame 3) (rp3142)) (by decide)

private def p1673254 : Perm (Fin 7) := mkPerm (![0,5,6,2,1,4,3]) (![0,4,3,6,5,1,2]) (by decide) (by decide)

private def p1673524 : Perm (Fin 7) := mkPerm (![0,5,6,2,4,1,3]) (![0,5,3,6,4,1,2]) (by decide) (by decide)

private def p1674253 : Perm (Fin 7) := mkPerm (![0,5,6,3,1,4,2]) (![0,4,6,3,5,1,2]) (by decide) (by decide)

private def p1674523 : Perm (Fin 7) := mkPerm (![0,5,6,3,4,1,2]) (![0,5,6,3,4,1,2]) (by decide) (by decide)

private theorem rp1674523 : Reached p1674523 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨3,by decide⟩,p123⟩ : Frame 3) (Reached.reflect (rp2143))) (by decide)

private def p2143765 : Perm (Fin 7) := mkPerm (![1,0,3,2,6,5,4]) (![1,0,3,2,6,5,4]) (by decide) (by decide)

private theorem rp2143765 : Reached p2143765 := rename (Reached.enclose (⟨⟨4,by decide⟩,⟨4,by decide⟩,p2143⟩ : Frame 4) (rp321)) (by decide)

private def p25143 : Perm (Fin 5) := mkPerm (![1,4,0,3,2]) (![2,0,4,3,1]) (by decide) (by decide)

private theorem rp25143 : Reached p25143 := .window ⟨![1,3,4],by decide,by decide⟩ ⟨![(1,0),(1,2),(0,2),(2,1),(2,0)],by decide,by decide⟩

private def p21 : Perm (Fin 2) := mkPerm (![1,0]) (![1,0]) (by decide) (by decide)

private def p2147365 : Perm (Fin 7) := mkPerm (![1,0,3,6,2,5,4]) (![1,0,4,2,6,5,3]) (by decide) (by decide)

private theorem rp2147365 : Reached p2147365 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (rp25143)) (by decide)

private def p41532 : Perm (Fin 5) := mkPerm (![3,0,4,2,1]) (![1,4,3,0,2]) (by decide) (by decide)

private theorem rp41532 : Reached p41532 := .window ⟨![0,3,4],by decide,by decide⟩ ⟨![(1,2),(0,2),(3,0),(2,1),(2,0)],by decide,by decide⟩

private def p2147635 : Perm (Fin 7) := mkPerm (![1,0,3,6,5,2,4]) (![1,0,5,2,6,4,3]) (by decide) (by decide)

private theorem rp2147635 : Reached p2147635 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (Reached.transpose (rp41532))) (by decide)

private def p2153764 : Perm (Fin 7) := mkPerm (![1,0,4,2,6,5,3]) (![1,0,3,6,2,5,4]) (by decide) (by decide)

private def p2154376 : Perm (Fin 7) := mkPerm (![1,0,4,3,2,6,5]) (![1,0,4,3,2,6,5]) (by decide) (by decide)

private theorem rp2154376 : Reached p2154376 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p2143⟩ : Frame 4) (rp321)) (by decide)

private def p2154736 : Perm (Fin 7) := mkPerm (![1,0,4,3,6,2,5]) (![1,0,5,3,2,6,4]) (by decide) (by decide)

private theorem rp2154736 : Reached p2154736 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp25143)))))) (by decide)

private def p213 : Perm (Fin 3) := mkPerm (![1,0,2]) (![1,0,2]) (by decide) (by decide)

private def p2154763 : Perm (Fin 7) := mkPerm (![1,0,4,3,6,5,2]) (![1,0,6,3,2,5,4]) (by decide) (by decide)

private theorem rp2154763 : Reached p2154763 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨3,by decide⟩,p213⟩ : Frame 3) (rp2143)) (by decide)

private def p42513 : Perm (Fin 5) := mkPerm (![3,1,4,0,2]) (![3,1,4,0,2]) (by decide) (by decide)

private theorem rp42513 : Reached p42513 := .window ⟨![0,1,3],by decide,by decide⟩ ⟨![(5,0),(4,0),(5,1),(4,1),(4,2)],by decide,by decide⟩

private def p2157364 : Perm (Fin 7) := mkPerm (![1,0,4,6,2,5,3]) (![1,0,4,6,2,5,3]) (by decide) (by decide)

private theorem rp2157364 : Reached p2157364 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (Reached.reflect (Reached.transpose (Reached.reflect (rp42513))))) (by decide)

private def p2157436 : Perm (Fin 7) := mkPerm (![1,0,4,6,3,2,5]) (![1,0,5,4,2,6,3]) (by decide) (by decide)

private theorem rp2157436 : Reached p2157436 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (Reached.reflect (Reached.transpose (Reached.reflect (rp41532))))) (by decide)

private def p2157463 : Perm (Fin 7) := mkPerm (![1,0,4,6,3,5,2]) (![1,0,6,4,2,5,3]) (by decide) (by decide)

private theorem rp2157463 : Reached p2157463 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨3,by decide⟩,p213⟩ : Frame 3) (Reached.reflect (rp3142))) (by decide)

private def p45132 : Perm (Fin 5) := mkPerm (![3,4,0,2,1]) (![2,4,3,0,1]) (by decide) (by decide)

private theorem rp45132 : Reached p45132 := .window ⟨![0,3,4],by decide,by decide⟩ ⟨![(3,1),(3,2),(2,2),(4,0),(4,1)],by decide,by decide⟩

private def p2157634 : Perm (Fin 7) := mkPerm (![1,0,4,6,5,2,3]) (![1,0,5,6,2,4,3]) (by decide) (by decide)

private theorem rp2157634 : Reached p2157634 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (Reached.transpose (rp45132))) (by decide)

private def p2163754 : Perm (Fin 7) := mkPerm (![1,0,5,2,6,4,3]) (![1,0,3,6,5,2,4]) (by decide) (by decide)

private def p2164375 : Perm (Fin 7) := mkPerm (![1,0,5,3,2,6,4]) (![1,0,4,3,6,2,5]) (by decide) (by decide)

private def p2164735 : Perm (Fin 7) := mkPerm (![1,0,5,3,6,2,4]) (![1,0,5,3,6,2,4]) (by decide) (by decide)

private theorem rp2164735 : Reached p2164735 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (rp42513)) (by decide)

private def p2164753 : Perm (Fin 7) := mkPerm (![1,0,5,3,6,4,2]) (![1,0,6,3,5,2,4]) (by decide) (by decide)

private theorem rp2164753 : Reached p2164753 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨3,by decide⟩,p213⟩ : Frame 3) (rp3142)) (by decide)

private def p2165374 : Perm (Fin 7) := mkPerm (![1,0,5,4,2,6,3]) (![1,0,4,6,3,2,5]) (by decide) (by decide)

private def p2165734 : Perm (Fin 7) := mkPerm (![1,0,5,4,6,2,3]) (![1,0,5,6,3,2,4]) (by decide) (by decide)

private theorem rp2165734 : Reached p2165734 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp45132)))))) (by decide)

private def p2167354 : Perm (Fin 7) := mkPerm (![1,0,5,6,2,4,3]) (![1,0,4,6,5,2,3]) (by decide) (by decide)

private def p2167435 : Perm (Fin 7) := mkPerm (![1,0,5,6,3,2,4]) (![1,0,5,4,6,2,3]) (by decide) (by decide)

private def p2167453 : Perm (Fin 7) := mkPerm (![1,0,5,6,3,4,2]) (![1,0,6,4,5,2,3]) (by decide) (by decide)

private theorem rp2167453 : Reached p2167453 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨3,by decide⟩,p213⟩ : Frame 3) (Reached.reflect (rp2143))) (by decide)

private def p45312 : Perm (Fin 5) := mkPerm (![3,4,2,0,1]) (![3,4,2,0,1]) (by decide) (by decide)

private theorem rp45312 : Reached p45312 := .spiral (η:=p3412) (by unfold Classes39.Spiral.forbidden; decide) ⟨![0,1,3,4],by decide,by decide⟩ ⟨![(2,1),(2,0),(3,1),(4,1),(4,0)],by decide,by decide⟩

private def p2167534 : Perm (Fin 7) := mkPerm (![1,0,5,6,4,2,3]) (![1,0,5,6,4,2,3]) (by decide) (by decide)

private theorem rp2167534 : Reached p2167534 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (rp45312)) (by decide)

private def p2174365 : Perm (Fin 7) := mkPerm (![1,0,6,3,2,5,4]) (![1,0,4,3,6,5,2]) (by decide) (by decide)

private def p2174635 : Perm (Fin 7) := mkPerm (![1,0,6,3,5,2,4]) (![1,0,5,3,6,4,2]) (by decide) (by decide)

private def p2175364 : Perm (Fin 7) := mkPerm (![1,0,6,4,2,5,3]) (![1,0,4,6,3,5,2]) (by decide) (by decide)

private def p2175634 : Perm (Fin 7) := mkPerm (![1,0,6,4,5,2,3]) (![1,0,5,6,3,4,2]) (by decide) (by decide)

private def p2413 : Perm (Fin 4) := mkPerm (![1,3,0,2]) (![2,0,3,1]) (by decide) (by decide)

private def p2413765 : Perm (Fin 7) := mkPerm (![1,3,0,2,6,5,4]) (![2,0,3,1,6,5,4]) (by decide) (by decide)

private theorem rp2413765 : Reached p2413765 := rename (Reached.enclose (⟨⟨4,by decide⟩,⟨4,by decide⟩,p2413⟩ : Frame 4) (rp321)) (by decide)

private def p4216375 : Perm (Fin 7) := mkPerm (![3,1,0,5,2,6,4]) (![2,1,4,0,6,3,5]) (by decide) (by decide)

private theorem rp4216375 : Reached p4216375 := .window ⟨![0,1,2],by decide,by decide⟩ ⟨![(3,0),(2,1),(2,0),(3,1),(2,2),(5,0),(4,0)],by decide,by decide⟩

private def p2417365 : Perm (Fin 7) := mkPerm (![1,3,0,6,2,5,4]) (![2,0,4,1,6,5,3]) (by decide) (by decide)

private theorem rp2417365 : Reached p2417365 := rename (Reached.reflect (Reached.transpose (Reached.reflect (rp4216375)))) (by decide)

private def p3162754 : Perm (Fin 7) := mkPerm (![2,0,5,1,6,4,3]) (![1,3,0,6,5,2,4]) (by decide) (by decide)

private theorem rp3162754 : Reached p3162754 := .window ⟨![2,5,6],by decide,by decide⟩ ⟨![(1,0),(0,0),(1,2),(0,2),(3,0),(2,1),(2,0)],by decide,by decide⟩

private def p2417635 : Perm (Fin 7) := mkPerm (![1,3,0,6,5,2,4]) (![2,0,5,1,6,4,3]) (by decide) (by decide)

private theorem rp2417635 : Reached p2417635 := rename (Reached.transpose (rp3162754)) (by decide)

private def p2431 : Perm (Fin 4) := mkPerm (![1,3,2,0]) (![3,0,2,1]) (by decide) (by decide)

private def p2431765 : Perm (Fin 7) := mkPerm (![1,3,2,0,6,5,4]) (![3,0,2,1,6,5,4]) (by decide) (by decide)

private theorem rp2431765 : Reached p2431765 := rename (Reached.enclose (⟨⟨4,by decide⟩,⟨4,by decide⟩,p2431⟩ : Frame 4) (rp321)) (by decide)

private def p4672315 : Perm (Fin 7) := mkPerm (![3,5,6,1,2,0,4]) (![5,3,4,0,6,1,2]) (by decide) (by decide)

private theorem rp4672315 : Reached p4672315 := .tiles ⟨0,3,5,by decide⟩ ⟨fun _ => false,![((1,2),0),((3,0),0),((3,0),1),((2,1),0),((2,1),1),((2,0),0),((2,2),0)],by decide,by decide⟩

private def p2437165 : Perm (Fin 7) := mkPerm (![1,3,2,6,0,5,4]) (![4,0,2,1,6,5,3]) (by decide) (by decide)

private theorem rp2437165 : Reached p2437165 := rename (Reached.reflect (Reached.transpose (rp4672315))) (by decide)

private def p4572316 : Perm (Fin 7) := mkPerm (![3,4,6,1,2,0,5]) (![5,3,4,0,1,6,2]) (by decide) (by decide)

private theorem rp4572316 : Reached p4572316 := .tiles ⟨0,3,5,by decide⟩ ⟨fun _ => false,![((3,1),0),((3,2),0),((5,0),0),((4,0),0),((4,0),1),((4,1),0),((4,2),0)],by decide,by decide⟩

private def p2437615 : Perm (Fin 7) := mkPerm (![1,3,2,6,5,0,4]) (![5,0,2,1,6,4,3]) (by decide) (by decide)

private theorem rp2437615 : Reached p2437615 := rename (Reached.reflect (Reached.transpose (rp4572316))) (by decide)

private def p4162753 : Perm (Fin 7) := mkPerm (![3,0,5,1,6,4,2]) (![1,3,6,0,5,2,4]) (by decide) (by decide)

private theorem rp4162753 : Reached p4162753 := .window ⟨![2,5,6],by decide,by decide⟩ ⟨![(1,1),(0,1),(1,2),(0,2),(3,0),(2,1),(2,0)],by decide,by decide⟩

private def p2471635 : Perm (Fin 7) := mkPerm (![1,3,6,0,5,2,4]) (![3,0,5,1,6,4,2]) (by decide) (by decide)

private theorem rp2471635 : Reached p2471635 := rename (Reached.transpose (rp4162753)) (by decide)

private def p2473165 : Perm (Fin 7) := mkPerm (![1,3,6,2,0,5,4]) (![4,0,3,1,6,5,2]) (by decide) (by decide)

private theorem rp2473165 : Reached p2473165 := .tiles ⟨1,3,4,by decide⟩ ⟨fun x => decide (x=(2,2)),![((1,1),0),((1,2),0),((3,0),0),((2,1),0),((2,0),0),((2,2),0),((2,2),1)],by decide,by decide⟩

private def p3572416 : Perm (Fin 7) := mkPerm (![2,4,6,1,3,0,5]) (![5,3,0,4,1,6,2]) (by decide) (by decide)

private theorem rp3572416 : Reached p3572416 := .spiral (η:=p3412) (by unfold Classes39.Spiral.forbidden; decide) ⟨![1,2,3,4],by decide,by decide⟩ ⟨![(3,0),(2,1),(2,0),(0,2),(1,2),(0,1),(1,1)],by decide,by decide⟩

private def p2473615 : Perm (Fin 7) := mkPerm (![1,3,6,2,5,0,4]) (![5,0,3,1,6,4,2]) (by decide) (by decide)

private theorem rp2473615 : Reached p2473615 := rename (Reached.reflect (Reached.transpose (rp3572416))) (by decide)

private def p2514376 : Perm (Fin 7) := mkPerm (![1,4,0,3,2,6,5]) (![2,0,4,3,1,6,5]) (by decide) (by decide)

private def p3164275 : Perm (Fin 7) := mkPerm (![2,0,5,3,1,6,4]) (![1,4,0,3,6,2,5]) (by decide) (by decide)

private theorem rp3164275 : Reached p3164275 := .window ⟨![2,3,4],by decide,by decide⟩ ⟨![(1,1),(0,1),(3,0),(2,1),(2,0),(3,1),(2,2)],by decide,by decide⟩

private def p2514736 : Perm (Fin 7) := mkPerm (![1,4,0,3,6,2,5]) (![2,0,5,3,1,6,4]) (by decide) (by decide)

private theorem rp2514736 : Reached p2514736 := rename (Reached.transpose (rp3164275)) (by decide)

private def p2514763 : Perm (Fin 7) := mkPerm (![1,4,0,3,6,5,2]) (![2,0,6,3,1,5,4]) (by decide) (by decide)

private theorem rp2514763 : Reached p2514763 := .tiles ⟨1,3,6,by decide⟩ ⟨fun x => decide (x=(5,1)),![((3,0),0),((3,1),0),((2,2),0),((4,0),0),((5,1),0),((5,1),1),((4,1),0)],by decide,by decide⟩

private def p3157264 : Perm (Fin 7) := mkPerm (![2,0,4,6,1,5,3]) (![1,4,0,6,2,5,3]) (by decide) (by decide)

private theorem rp3157264 : Reached p3157264 := .window ⟨![3,5,6],by decide,by decide⟩ ⟨![(1,0),(0,0),(1,1),(1,2),(0,2),(2,1),(2,0)],by decide,by decide⟩

private def p2517364 : Perm (Fin 7) := mkPerm (![1,4,0,6,2,5,3]) (![2,0,4,6,1,5,3]) (by decide) (by decide)

private theorem rp2517364 : Reached p2517364 := rename (Reached.transpose (rp3157264)) (by decide)

private def p4163275 : Perm (Fin 7) := mkPerm (![3,0,5,2,1,6,4]) (![1,4,3,0,6,2,5]) (by decide) (by decide)

private theorem rp4163275 : Reached p4163275 := .window ⟨![0,3,4],by decide,by decide⟩ ⟨![(1,2),(0,2),(3,0),(2,1),(2,0),(3,1),(2,2)],by decide,by decide⟩

private def p2517436 : Perm (Fin 7) := mkPerm (![1,4,0,6,3,2,5]) (![2,0,5,4,1,6,3]) (by decide) (by decide)

private theorem rp2517436 : Reached p2517436 := rename (Reached.reflect (Reached.transpose (Reached.reflect (rp4163275)))) (by decide)

private def p3167254 : Perm (Fin 7) := mkPerm (![2,0,5,6,1,4,3]) (![1,4,0,6,5,2,3]) (by decide) (by decide)

private theorem rp3167254 : Reached p3167254 := .window ⟨![2,5,6],by decide,by decide⟩ ⟨![(3,0),(2,1),(3,1),(3,2),(2,2),(4,0),(4,1)],by decide,by decide⟩

private def p2517634 : Perm (Fin 7) := mkPerm (![1,4,0,6,5,2,3]) (![2,0,5,6,1,4,3]) (by decide) (by decide)

private theorem rp2517634 : Reached p2517634 := rename (Reached.transpose (rp3167254)) (by decide)

private def p2531764 : Perm (Fin 7) := mkPerm (![1,4,2,0,6,5,3]) (![3,0,2,6,1,5,4]) (by decide) (by decide)

private theorem rp2531764 : Reached p2531764 := .tiles ⟨1,2,3,by decide⟩ ⟨fun x => decide (x=(3,1)),![((1,1),0),((3,0),0),((2,1),0),((2,0),0),((3,1),0),((3,1),1),((2,2),0)],by decide,by decide⟩

private def p2541376 : Perm (Fin 7) := mkPerm (![1,4,3,0,2,6,5]) (![3,0,4,2,1,6,5]) (by decide) (by decide)

private def p2541736 : Perm (Fin 7) := mkPerm (![1,4,3,0,6,2,5]) (![3,0,5,2,1,6,4]) (by decide) (by decide)

private def p6347125 : Perm (Fin 7) := mkPerm (![5,2,3,6,0,1,4]) (![4,5,1,2,6,0,3]) (by decide) (by decide)

private theorem rp6347125 : Reached p6347125 := .tiles ⟨0,1,4,by decide⟩ ⟨fun _ => false,![((5,0),0),((4,0),0),((4,0),1),((5,1),0),((4,1),0),((4,1),1),((4,2),0)],by decide,by decide⟩

private def p2541763 : Perm (Fin 7) := mkPerm (![1,4,3,0,6,5,2]) (![3,0,6,2,1,5,4]) (by decide) (by decide)

private theorem rp2541763 : Reached p2541763 := rename (Reached.reflect (rp6347125)) (by decide)

private def p2547163 : Perm (Fin 7) := mkPerm (![1,4,3,6,0,5,2]) (![4,0,6,2,1,5,3]) (by decide) (by decide)

private theorem rp2547163 : Reached p2547163 := .tiles ⟨3,5,6,by decide⟩ ⟨fun x => decide (x=(1,1)),![((1,0),0),((1,1),0),((1,1),1),((1,2),0),((0,2),0),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p2547613 : Perm (Fin 7) := mkPerm (![1,4,3,6,5,0,2]) (![5,0,6,2,1,4,3]) (by decide) (by decide)

private theorem rp2547613 : Reached p2547613 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨3,by decide⟩,p213⟩ : Frame 3) (rp2143)) (by decide)

private def p2571634 : Perm (Fin 7) := mkPerm (![1,4,6,0,5,2,3]) (![3,0,5,6,1,4,2]) (by decide) (by decide)

private theorem rp2571634 : Reached p2571634 := .tiles ⟨2,4,5,by decide⟩ ⟨fun _ => false,![((1,0),0),((1,1),0),((1,2),0),((0,2),0),((2,1),0),((2,0),0),((2,0),1)],by decide,by decide⟩

private def p2574613 : Perm (Fin 7) := mkPerm (![1,4,6,3,5,0,2]) (![5,0,6,3,1,4,2]) (by decide) (by decide)

private theorem rp2574613 : Reached p2574613 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨3,by decide⟩,p213⟩ : Frame 3) (Reached.reflect (rp3142))) (by decide)

private def p6312754 : Perm (Fin 7) := mkPerm (![5,2,0,1,6,4,3]) (![2,3,1,6,5,0,4]) (by decide) (by decide)

private theorem rp6312754 : Reached p6312754 := .tiles ⟨0,1,2,by decide⟩ ⟨fun x => decide (x=(2,2)),![((3,0),0),((2,1),0),((2,0),0),((2,0),1),((3,1),0),((2,2),0),((2,2),1)],by decide,by decide⟩

private def p2576134 : Perm (Fin 7) := mkPerm (![1,4,6,5,0,2,3]) (![4,0,5,6,1,3,2]) (by decide) (by decide)

private theorem rp2576134 : Reached p2576134 := rename (Reached.reflect (rp6312754)) (by decide)

private def p3157426 : Perm (Fin 7) := mkPerm (![2,0,4,6,3,1,5]) (![1,5,0,4,2,6,3]) (by decide) (by decide)

private theorem rp3157426 : Reached p3157426 := .window ⟨![2,4,5],by decide,by decide⟩ ⟨![(1,1),(0,1),(1,2),(3,0),(2,1),(2,0),(2,2)],by decide,by decide⟩

private def p2615374 : Perm (Fin 7) := mkPerm (![1,5,0,4,2,6,3]) (![2,0,4,6,3,1,5]) (by decide) (by decide)

private theorem rp2615374 : Reached p2615374 := rename (Reached.transpose (rp3157426)) (by decide)

private def p4513726 : Perm (Fin 7) := mkPerm (![3,4,0,2,6,1,5]) (![2,5,3,0,1,6,4]) (by decide) (by decide)

private theorem rp4513726 : Reached p4513726 := .window ⟨![0,3,5],by decide,by decide⟩ ⟨![(3,1),(3,2),(2,2),(4,0),(5,1),(4,1),(4,2)],by decide,by decide⟩

private def p2615734 : Perm (Fin 7) := mkPerm (![1,5,0,4,6,2,3]) (![2,0,5,6,3,1,4]) (by decide) (by decide)

private theorem rp2615734 : Reached p2615734 := rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp4513726))))) (by decide)

private def p2617453 : Perm (Fin 7) := mkPerm (![1,5,0,6,3,4,2]) (![2,0,6,4,5,1,3]) (by decide) (by decide)

private theorem rp2617453 : Reached p2617453 := .tiles ⟨1,4,6,by decide⟩ ⟨fun _ => false,![((1,0),0),((1,2),0),((0,2),0),((3,0),0),((2,1),0),((2,1),1),((2,0),0)],by decide,by decide⟩

private def p2617534 : Perm (Fin 7) := mkPerm (![1,5,0,6,4,2,3]) (![2,0,5,6,4,1,3]) (by decide) (by decide)

private theorem rp2617534 : Reached p2617534 := .tiles ⟨1,4,5,by decide⟩ ⟨fun _ => false,![((1,0),0),((1,2),0),((0,2),0),((3,0),0),((2,1),0),((2,0),0),((2,0),1)],by decide,by decide⟩

private def p2631754 : Perm (Fin 7) := mkPerm (![1,5,2,0,6,4,3]) (![3,0,2,6,5,1,4]) (by decide) (by decide)

private theorem rp2631754 : Reached p2631754 := .tiles ⟨1,2,3,by decide⟩ ⟨fun x => decide (x=(2,2)),![((1,1),0),((3,0),0),((2,1),0),((2,0),0),((3,1),0),((2,2),0),((2,2),1)],by decide,by decide⟩

private def p2641375 : Perm (Fin 7) := mkPerm (![1,5,3,0,2,6,4]) (![3,0,4,2,6,1,5]) (by decide) (by decide)

private def p3517426 : Perm (Fin 7) := mkPerm (![2,4,0,6,3,1,5]) (![2,5,0,4,1,6,3]) (by decide) (by decide)

private theorem rp3517426 : Reached p3517426 := .window ⟨![1,4,5],by decide,by decide⟩ ⟨![(1,1),(1,2),(0,2),(3,0),(2,1),(2,0),(2,2)],by decide,by decide⟩

private def p2641735 : Perm (Fin 7) := mkPerm (![1,5,3,0,6,2,4]) (![3,0,5,2,6,1,4]) (by decide) (by decide)

private theorem rp2641735 : Reached p2641735 := rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3517426))))) (by decide)

private def p2647513 : Perm (Fin 7) := mkPerm (![1,5,3,6,4,0,2]) (![5,0,6,2,4,1,3]) (by decide) (by decide)

private theorem rp2647513 : Reached p2647513 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨3,by decide⟩,p213⟩ : Frame 3) (rp3142)) (by decide)

private def p4517326 : Perm (Fin 7) := mkPerm (![3,4,0,6,2,1,5]) (![2,5,4,0,1,6,3]) (by decide) (by decide)

private theorem rp4517326 : Reached p4517326 := .window ⟨![0,4,5],by decide,by decide⟩ ⟨![(3,1),(3,2),(2,2),(5,0),(4,0),(4,1),(4,2)],by decide,by decide⟩

private def p2651734 : Perm (Fin 7) := mkPerm (![1,5,4,0,6,2,3]) (![3,0,5,6,2,1,4]) (by decide) (by decide)

private theorem rp2651734 : Reached p2651734 := rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp4517326))))) (by decide)

private def p6231754 : Perm (Fin 7) := mkPerm (![5,1,2,0,6,4,3]) (![3,1,2,6,5,0,4]) (by decide) (by decide)

private theorem rp6231754 : Reached p6231754 := .tiles ⟨0,1,3,by decide⟩ ⟨fun x => decide (x=(2,2)),![((3,0),0),((2,1),0),((2,1),1),((2,0),0),((3,1),0),((2,2),0),((2,2),1)],by decide,by decide⟩

private def p2657134 : Perm (Fin 7) := mkPerm (![1,5,4,6,0,2,3]) (![4,0,5,6,2,1,3]) (by decide) (by decide)

private theorem rp2657134 : Reached p2657134 := rename (Reached.reflect (rp6231754)) (by decide)

private def p6217534 : Perm (Fin 7) := mkPerm (![5,1,0,6,4,2,3]) (![2,1,5,6,4,0,3]) (by decide) (by decide)

private theorem rp6217534 : Reached p6217534 := .tiles ⟨0,4,5,by decide⟩ ⟨fun x => decide (x=(0,2)),![((1,2),0),((0,2),0),((0,2),1),((3,0),0),((2,1),0),((2,0),0),((2,0),1)],by decide,by decide⟩

private def p2671354 : Perm (Fin 7) := mkPerm (![1,5,6,0,2,4,3]) (![3,0,4,6,5,1,2]) (by decide) (by decide)

private theorem rp2671354 : Reached p2671354 := rename (Reached.reflect (rp6217534)) (by decide)

private def p6217453 : Perm (Fin 7) := mkPerm (![5,1,0,6,3,4,2]) (![2,1,6,4,5,0,3]) (by decide) (by decide)

private theorem rp6217453 : Reached p6217453 := .tiles ⟨0,4,6,by decide⟩ ⟨fun x => decide (x=(0,2)),![((1,2),0),((0,2),0),((0,2),1),((3,0),0),((2,1),0),((2,1),1),((2,0),0)],by decide,by decide⟩

private def p2671435 : Perm (Fin 7) := mkPerm (![1,5,6,0,3,2,4]) (![3,0,5,4,6,1,2]) (by decide) (by decide)

private theorem rp2671435 : Reached p2671435 := rename (Reached.reflect (rp6217453)) (by decide)

private def p2671453 : Perm (Fin 7) := mkPerm (![1,5,6,0,3,4,2]) (![3,0,6,4,5,1,2]) (by decide) (by decide)

private theorem rp2671453 : Reached p2671453 := .tiles ⟨1,4,6,by decide⟩ ⟨fun _ => false,![((3,0),0),((3,1),0),((3,2),0),((2,2),0),((4,0),0),((4,0),1),((4,1),0)],by decide,by decide⟩

private def p2671534 : Perm (Fin 7) := mkPerm (![1,5,6,0,4,2,3]) (![3,0,5,6,4,1,2]) (by decide) (by decide)

private theorem rp2671534 : Reached p2671534 := .tiles ⟨1,4,5,by decide⟩ ⟨fun _ => false,![((3,0),0),((3,1),0),((3,2),0),((2,2),0),((4,0),0),((4,1),0),((4,1),1)],by decide,by decide⟩

private def p2673154 : Perm (Fin 7) := mkPerm (![1,5,6,2,0,4,3]) (![4,0,3,6,5,1,2]) (by decide) (by decide)

private theorem rp2673154 : Reached p2673154 := .tiles ⟨1,3,4,by decide⟩ ⟨fun x => decide (x=(2,2)),![((1,1),0),((3,0),0),((3,0),1),((2,1),0),((2,0),0),((2,2),0),((2,2),1)],by decide,by decide⟩

private def p3257416 : Perm (Fin 7) := mkPerm (![2,1,4,6,3,0,5]) (![5,1,0,4,2,6,3]) (by decide) (by decide)

private theorem rp3257416 : Reached p3257416 := .tiles ⟨2,4,5,by decide⟩ ⟨fun x => decide (x=(1,1)),![((1,1),0),((1,1),1),((1,2),0),((3,0),0),((2,1),0),((2,0),0),((2,2),0)],by decide,by decide⟩

private def p2673514 : Perm (Fin 7) := mkPerm (![1,5,6,2,4,0,3]) (![5,0,3,6,4,1,2]) (by decide) (by decide)

private theorem rp2673514 : Reached p2673514 := rename (Reached.reflect (Reached.transpose (rp3257416))) (by decide)

private def p5164723 : Perm (Fin 7) := mkPerm (![4,0,5,3,6,1,2]) (![1,5,6,3,0,2,4]) (by decide) (by decide)

private theorem rp5164723 : Reached p5164723 := .tiles ⟨0,3,5,by decide⟩ ⟨fun _ => false,![((3,1),0),((2,2),0),((5,0),0),((4,0),0),((5,1),0),((4,1),0),((4,1),1)],by decide,by decide⟩

private def p2674135 : Perm (Fin 7) := mkPerm (![1,5,6,3,0,2,4]) (![4,0,5,3,6,1,2]) (by decide) (by decide)

private theorem rp2674135 : Reached p2674135 := rename (Reached.transpose (rp5164723)) (by decide)

private def p2674513 : Perm (Fin 7) := mkPerm (![1,5,6,3,4,0,2]) (![5,0,6,3,4,1,2]) (by decide) (by decide)

private theorem rp2674513 : Reached p2674513 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨3,by decide⟩,p213⟩ : Frame 3) (Reached.reflect (rp2143))) (by decide)

private def p5167423 : Perm (Fin 7) := mkPerm (![4,0,5,6,3,1,2]) (![1,5,6,4,0,2,3]) (by decide) (by decide)

private theorem rp5167423 : Reached p5167423 := .tiles ⟨0,4,5,by decide⟩ ⟨fun _ => false,![((1,2),0),((0,2),0),((3,0),0),((3,0),1),((2,1),0),((2,0),0),((2,0),1)],by decide,by decide⟩

private def p2675134 : Perm (Fin 7) := mkPerm (![1,5,6,4,0,2,3]) (![4,0,5,6,3,1,2]) (by decide) (by decide)

private theorem rp2675134 : Reached p2675134 := rename (Reached.transpose (rp5167423)) (by decide)

private def p2714365 : Perm (Fin 7) := mkPerm (![1,6,0,3,2,5,4]) (![2,0,4,3,6,5,1]) (by decide) (by decide)

private def p2714635 : Perm (Fin 7) := mkPerm (![1,6,0,3,5,2,4]) (![2,0,5,3,6,4,1]) (by decide) (by decide)

private def p2715364 : Perm (Fin 7) := mkPerm (![1,6,0,4,2,5,3]) (![2,0,4,6,3,5,1]) (by decide) (by decide)

private def p2715634 : Perm (Fin 7) := mkPerm (![1,6,0,4,5,2,3]) (![2,0,5,6,3,4,1]) (by decide) (by decide)

private def p2741365 : Perm (Fin 7) := mkPerm (![1,6,3,0,2,5,4]) (![3,0,4,2,6,5,1]) (by decide) (by decide)

private def p2746135 : Perm (Fin 7) := mkPerm (![1,6,3,5,0,2,4]) (![4,0,5,2,6,3,1]) (by decide) (by decide)

private def p2756134 : Perm (Fin 7) := mkPerm (![1,6,4,5,0,2,3]) (![4,0,5,6,2,3,1]) (by decide) (by decide)

private def p3142765 : Perm (Fin 7) := mkPerm (![2,0,3,1,6,5,4]) (![1,3,0,2,6,5,4]) (by decide) (by decide)

private def p3152764 : Perm (Fin 7) := mkPerm (![2,0,4,1,6,5,3]) (![1,3,0,6,2,5,4]) (by decide) (by decide)

private def p3154276 : Perm (Fin 7) := mkPerm (![2,0,4,3,1,6,5]) (![1,4,0,3,2,6,5]) (by decide) (by decide)

private def p3154762 : Perm (Fin 7) := mkPerm (![2,0,4,3,6,5,1]) (![1,6,0,3,2,5,4]) (by decide) (by decide)

private def p3157462 : Perm (Fin 7) := mkPerm (![2,0,4,6,3,5,1]) (![1,6,0,4,2,5,3]) (by decide) (by decide)

private def p3164752 : Perm (Fin 7) := mkPerm (![2,0,5,3,6,4,1]) (![1,6,0,3,5,2,4]) (by decide) (by decide)

private def p3165274 : Perm (Fin 7) := mkPerm (![2,0,5,4,1,6,3]) (![1,4,0,6,3,2,5]) (by decide) (by decide)

private def p3167425 : Perm (Fin 7) := mkPerm (![2,0,5,6,3,1,4]) (![1,5,0,4,6,2,3]) (by decide) (by decide)

private def p3167452 : Perm (Fin 7) := mkPerm (![2,0,5,6,3,4,1]) (![1,6,0,4,5,2,3]) (by decide) (by decide)

private def p3167524 : Perm (Fin 7) := mkPerm (![2,0,5,6,4,1,3]) (![1,5,0,6,4,2,3]) (by decide) (by decide)

private def p3174265 : Perm (Fin 7) := mkPerm (![2,0,6,3,1,5,4]) (![1,4,0,3,6,5,2]) (by decide) (by decide)

private def p3175624 : Perm (Fin 7) := mkPerm (![2,0,6,4,5,1,3]) (![1,5,0,6,3,4,2]) (by decide) (by decide)

private def p3214765 : Perm (Fin 7) := mkPerm (![2,1,0,3,6,5,4]) (![2,1,0,3,6,5,4]) (by decide) (by decide)

private theorem rp3214765 : Reached p3214765 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p1432⟩ : Frame 4) (rp321)) (by decide)

private def p3215476 : Perm (Fin 7) := mkPerm (![2,1,0,4,3,6,5]) (![2,1,0,4,3,6,5]) (by decide) (by decide)

private def p3215746 : Perm (Fin 7) := mkPerm (![2,1,0,4,6,3,5]) (![2,1,0,5,3,6,4]) (by decide) (by decide)

private def p3215764 : Perm (Fin 7) := mkPerm (![2,1,0,4,6,5,3]) (![2,1,0,6,3,5,4]) (by decide) (by decide)

private theorem rp3215764 : Reached p3215764 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p2431⟩ : Frame 4) (rp321)) (by decide)

private def p3216475 : Perm (Fin 7) := mkPerm (![2,1,0,5,3,6,4]) (![2,1,0,4,6,3,5]) (by decide) (by decide)

private def p3216547 : Perm (Fin 7) := mkPerm (![2,1,0,5,4,3,6]) (![2,1,0,5,4,3,6]) (by decide) (by decide)

private def p3216574 : Perm (Fin 7) := mkPerm (![2,1,0,5,4,6,3]) (![2,1,0,6,4,3,5]) (by decide) (by decide)

private def p3216745 : Perm (Fin 7) := mkPerm (![2,1,0,5,6,3,4]) (![2,1,0,5,6,3,4]) (by decide) (by decide)

private theorem rp3216745 : Reached p3216745 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p3412⟩ : Frame 4) (rp321)) (by decide)

private def p3421 : Perm (Fin 4) := mkPerm (![2,3,1,0]) (![3,2,0,1]) (by decide) (by decide)

private def p3216754 : Perm (Fin 7) := mkPerm (![2,1,0,5,6,4,3]) (![2,1,0,6,5,3,4]) (by decide) (by decide)

private theorem rp3216754 : Reached p3216754 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p3421⟩ : Frame 4) (rp321)) (by decide)

private def p3217465 : Perm (Fin 7) := mkPerm (![2,1,0,6,3,5,4]) (![2,1,0,4,6,5,3]) (by decide) (by decide)

private def p3217546 : Perm (Fin 7) := mkPerm (![2,1,0,6,4,3,5]) (![2,1,0,5,4,6,3]) (by decide) (by decide)

private def p4231 : Perm (Fin 4) := mkPerm (![3,1,2,0]) (![3,1,2,0]) (by decide) (by decide)

private def p3217564 : Perm (Fin 7) := mkPerm (![2,1,0,6,4,5,3]) (![2,1,0,6,4,5,3]) (by decide) (by decide)

private theorem rp3217564 : Reached p3217564 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p4231⟩ : Frame 4) (rp321)) (by decide)

private def p3217645 : Perm (Fin 7) := mkPerm (![2,1,0,6,5,3,4]) (![2,1,0,5,6,4,3]) (by decide) (by decide)

private def p3241765 : Perm (Fin 7) := mkPerm (![2,1,3,0,6,5,4]) (![3,1,0,2,6,5,4]) (by decide) (by decide)

private def p4673125 : Perm (Fin 7) := mkPerm (![3,5,6,2,0,1,4]) (![4,5,3,0,6,1,2]) (by decide) (by decide)

private theorem rp4673125 : Reached p4673125 := .tiles ⟨0,3,4,by decide⟩ ⟨fun _ => false,![((1,2),0),((3,0),0),((3,0),1),((2,1),0),((2,0),0),((2,0),1),((2,2),0)],by decide,by decide⟩

private def p3247165 : Perm (Fin 7) := mkPerm (![2,1,3,6,0,5,4]) (![4,1,0,2,6,5,3]) (by decide) (by decide)

private theorem rp3247165 : Reached p3247165 := rename (Reached.reflect (Reached.transpose (rp4673125))) (by decide)

private def p3247615 : Perm (Fin 7) := mkPerm (![2,1,3,6,5,0,4]) (![5,1,0,2,6,4,3]) (by decide) (by decide)

private def p3251476 : Perm (Fin 7) := mkPerm (![2,1,4,0,3,6,5]) (![3,1,0,4,2,6,5]) (by decide) (by decide)

private def p3251746 : Perm (Fin 7) := mkPerm (![2,1,4,0,6,3,5]) (![3,1,0,5,2,6,4]) (by decide) (by decide)

private def p4217365 : Perm (Fin 7) := mkPerm (![3,1,0,6,2,5,4]) (![2,1,4,0,6,5,3]) (by decide) (by decide)

private theorem rp4217365 : Reached p4217365 := .window ⟨![0,1,2],by decide,by decide⟩ ⟨![(3,0),(2,1),(2,0),(3,1),(2,2),(4,0),(4,1)],by decide,by decide⟩

private def p3251764 : Perm (Fin 7) := mkPerm (![2,1,4,0,6,5,3]) (![3,1,0,6,2,5,4]) (by decide) (by decide)

private theorem rp3251764 : Reached p3251764 := rename (Reached.transpose (rp4217365)) (by decide)

private def p3254176 : Perm (Fin 7) := mkPerm (![2,1,4,3,0,6,5]) (![4,1,0,3,2,6,5]) (by decide) (by decide)

private def p3254716 : Perm (Fin 7) := mkPerm (![2,1,4,3,6,0,5]) (![5,1,0,3,2,6,4]) (by decide) (by decide)

private def p3254761 : Perm (Fin 7) := mkPerm (![2,1,4,3,6,5,0]) (![6,1,0,3,2,5,4]) (by decide) (by decide)

private def p3257164 : Perm (Fin 7) := mkPerm (![2,1,4,6,0,5,3]) (![4,1,0,6,2,5,3]) (by decide) (by decide)

private theorem rp3257164 : Reached p3257164 := .tiles ⟨3,5,6,by decide⟩ ⟨fun x => decide (x=(1,0)),![((1,0),0),((1,0),1),((1,1),0),((1,2),0),((0,2),0),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p3257461 : Perm (Fin 7) := mkPerm (![2,1,4,6,3,5,0]) (![6,1,0,4,2,5,3]) (by decide) (by decide)

private def p3257614 : Perm (Fin 7) := mkPerm (![2,1,4,6,5,0,3]) (![5,1,0,6,2,4,3]) (by decide) (by decide)

private def p3261574 : Perm (Fin 7) := mkPerm (![2,1,5,0,4,6,3]) (![3,1,0,6,4,2,5]) (by decide) (by decide)

private def p4216735 : Perm (Fin 7) := mkPerm (![3,1,0,5,6,2,4]) (![2,1,5,0,6,3,4]) (by decide) (by decide)

private theorem rp4216735 : Reached p4216735 := .window ⟨![0,1,2],by decide,by decide⟩ ⟨![(3,0),(2,1),(2,0),(3,1),(3,2),(2,2),(4,0)],by decide,by decide⟩

private def p3261745 : Perm (Fin 7) := mkPerm (![2,1,5,0,6,3,4]) (![3,1,0,5,6,2,4]) (by decide) (by decide)

private theorem rp3261745 : Reached p3261745 := rename (Reached.transpose (rp4216735)) (by decide)

private def p5627134 : Perm (Fin 7) := mkPerm (![4,5,1,6,0,2,3]) (![4,2,5,6,0,1,3]) (by decide) (by decide)

private theorem rp5627134 : Reached p5627134 := .tiles ⟨0,2,4,by decide⟩ ⟨fun _ => false,![((5,0),0),((5,0),1),((4,0),0),((5,1),0),((4,1),0),((4,2),0),((4,2),1)],by decide,by decide⟩

private def p3261754 : Perm (Fin 7) := mkPerm (![2,1,5,0,6,4,3]) (![3,1,0,6,5,2,4]) (by decide) (by decide)

private theorem rp3261754 : Reached p3261754 := rename (Reached.reflect (rp5627134)) (by decide)

private def p3264175 : Perm (Fin 7) := mkPerm (![2,1,5,3,0,6,4]) (![4,1,0,3,6,2,5]) (by decide) (by decide)

private def p3264751 : Perm (Fin 7) := mkPerm (![2,1,5,3,6,4,0]) (![6,1,0,3,5,2,4]) (by decide) (by decide)

private def p3265147 : Perm (Fin 7) := mkPerm (![2,1,5,4,0,3,6]) (![4,1,0,5,3,2,6]) (by decide) (by decide)

private def p3265174 : Perm (Fin 7) := mkPerm (![2,1,5,4,0,6,3]) (![4,1,0,6,3,2,5]) (by decide) (by decide)

private def p3265714 : Perm (Fin 7) := mkPerm (![2,1,5,4,6,0,3]) (![5,1,0,6,3,2,4]) (by decide) (by decide)

private def p3267415 : Perm (Fin 7) := mkPerm (![2,1,5,6,3,0,4]) (![5,1,0,4,6,2,3]) (by decide) (by decide)

private def p3267451 : Perm (Fin 7) := mkPerm (![2,1,5,6,3,4,0]) (![6,1,0,4,5,2,3]) (by decide) (by decide)

private def p3267514 : Perm (Fin 7) := mkPerm (![2,1,5,6,4,0,3]) (![5,1,0,6,4,2,3]) (by decide) (by decide)

private def p3271465 : Perm (Fin 7) := mkPerm (![2,1,6,0,3,5,4]) (![3,1,0,4,6,5,2]) (by decide) (by decide)

private def p3271546 : Perm (Fin 7) := mkPerm (![2,1,6,0,4,3,5]) (![3,1,0,5,4,6,2]) (by decide) (by decide)

private def p3271564 : Perm (Fin 7) := mkPerm (![2,1,6,0,4,5,3]) (![3,1,0,6,4,5,2]) (by decide) (by decide)

private theorem rp3271564 : Reached p3271564 := .tiles ⟨2,4,6,by decide⟩ ⟨fun x => decide (x=(1,0)),![((1,0),0),((1,0),1),((1,2),0),((0,2),0),((2,1),0),((2,1),1),((2,0),0)],by decide,by decide⟩

private def p3271645 : Perm (Fin 7) := mkPerm (![2,1,6,0,5,3,4]) (![3,1,0,5,6,4,2]) (by decide) (by decide)

private theorem rp3271645 : Reached p3271645 := .tiles ⟨2,4,5,by decide⟩ ⟨fun x => decide (x=(1,0)),![((1,0),0),((1,0),1),((1,2),0),((0,2),0),((2,1),0),((2,0),0),((2,0),1)],by decide,by decide⟩

private def p3274165 : Perm (Fin 7) := mkPerm (![2,1,6,3,0,5,4]) (![4,1,0,3,6,5,2]) (by decide) (by decide)

private theorem rp3274165 : Reached p3274165 := .tiles ⟨2,3,4,by decide⟩ ⟨fun x => decide (x=(1,1) ∨ x=(2,2)),![((1,1),0),((1,1),1),((3,0),0),((2,1),0),((2,0),0),((2,2),0),((2,2),1)],by decide,by decide⟩

private def p3274615 : Perm (Fin 7) := mkPerm (![2,1,6,3,5,0,4]) (![5,1,0,3,6,4,2]) (by decide) (by decide)

private def p3275146 : Perm (Fin 7) := mkPerm (![2,1,6,4,0,3,5]) (![4,1,0,5,3,6,2]) (by decide) (by decide)

private def p3275614 : Perm (Fin 7) := mkPerm (![2,1,6,4,5,0,3]) (![5,1,0,6,3,4,2]) (by decide) (by decide)

private def p3412765 : Perm (Fin 7) := mkPerm (![2,3,0,1,6,5,4]) (![2,3,0,1,6,5,4]) (by decide) (by decide)

private def p3417265 : Perm (Fin 7) := mkPerm (![2,3,0,6,1,5,4]) (![2,4,0,1,6,5,3]) (by decide) (by decide)

private def p5471263 : Perm (Fin 7) := mkPerm (![4,3,6,0,1,5,2]) (![3,4,6,1,0,5,2]) (by decide) (by decide)

private theorem rp5471263 : Reached p5471263 := .tiles ⟨2,5,6,by decide⟩ ⟨fun x => decide (x=(1,1)),![((1,1),0),((1,1),1),((1,2),0),((0,2),0),((0,2),1),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p3417625 : Perm (Fin 7) := mkPerm (![2,3,0,6,5,1,4]) (![2,5,0,1,6,4,3]) (by decide) (by decide)

private theorem rp3417625 : Reached p3417625 := rename (Reached.reflect (rp5471263)) (by decide)

private def p3421765 : Perm (Fin 7) := mkPerm (![2,3,1,0,6,5,4]) (![3,2,0,1,6,5,4]) (by decide) (by decide)

private def p3427165 : Perm (Fin 7) := mkPerm (![2,3,1,6,0,5,4]) (![4,2,0,1,6,5,3]) (by decide) (by decide)

private def p3427615 : Perm (Fin 7) := mkPerm (![2,3,1,6,5,0,4]) (![5,2,0,1,6,4,3]) (by decide) (by decide)

private def p5417263 : Perm (Fin 7) := mkPerm (![4,3,0,6,1,5,2]) (![2,4,6,1,0,5,3]) (by decide) (by decide)

private theorem rp5417263 : Reached p5417263 := .tiles ⟨3,5,6,by decide⟩ ⟨fun x => decide (x=(1,1)),![((1,1),0),((1,1),1),((0,1),0),((1,2),0),((0,2),0),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p3471625 : Perm (Fin 7) := mkPerm (![2,3,6,0,5,1,4]) (![3,5,0,1,6,4,2]) (by decide) (by decide)

private theorem rp3471625 : Reached p3471625 := rename (Reached.reflect (rp5417263)) (by decide)

private def p3512764 : Perm (Fin 7) := mkPerm (![2,4,0,1,6,5,3]) (![2,3,0,6,1,5,4]) (by decide) (by decide)

private def p3514276 : Perm (Fin 7) := mkPerm (![2,4,0,3,1,6,5]) (![2,4,0,3,1,6,5]) (by decide) (by decide)

private def p3517264 : Perm (Fin 7) := mkPerm (![2,4,0,6,1,5,3]) (![2,4,0,6,1,5,3]) (by decide) (by decide)

private theorem rp3517264 : Reached p3517264 := .window ⟨![3,5,6],by decide,by decide⟩ ⟨![(1,0),(1,1),(0,1),(1,2),(0,2),(2,1),(2,0)],by decide,by decide⟩

private def p3521476 : Perm (Fin 7) := mkPerm (![2,4,1,0,3,6,5]) (![3,2,0,4,1,6,5]) (by decide) (by decide)

private def p3521746 : Perm (Fin 7) := mkPerm (![2,4,1,0,6,3,5]) (![3,2,0,5,1,6,4]) (by decide) (by decide)

private def p3521764 : Perm (Fin 7) := mkPerm (![2,4,1,0,6,5,3]) (![3,2,0,6,1,5,4]) (by decide) (by decide)

private def p3524176 : Perm (Fin 7) := mkPerm (![2,4,1,3,0,6,5]) (![4,2,0,3,1,6,5]) (by decide) (by decide)

private def p3524716 : Perm (Fin 7) := mkPerm (![2,4,1,3,6,0,5]) (![5,2,0,3,1,6,4]) (by decide) (by decide)

private def p3524761 : Perm (Fin 7) := mkPerm (![2,4,1,3,6,5,0]) (![6,2,0,3,1,5,4]) (by decide) (by decide)

private def p3527146 : Perm (Fin 7) := mkPerm (![2,4,1,6,0,3,5]) (![4,2,0,5,1,6,3]) (by decide) (by decide)

private def p3527614 : Perm (Fin 7) := mkPerm (![2,4,1,6,5,0,3]) (![5,2,0,6,1,4,3]) (by decide) (by decide)

private def p3541276 : Perm (Fin 7) := mkPerm (![2,4,3,0,1,6,5]) (![3,4,0,2,1,6,5]) (by decide) (by decide)

private def p3541762 : Perm (Fin 7) := mkPerm (![2,4,3,0,6,5,1]) (![3,6,0,2,1,5,4]) (by decide) (by decide)

private def p3547126 : Perm (Fin 7) := mkPerm (![2,4,3,6,0,1,5]) (![4,5,0,2,1,6,3]) (by decide) (by decide)

private def p3547162 : Perm (Fin 7) := mkPerm (![2,4,3,6,0,5,1]) (![4,6,0,2,1,5,3]) (by decide) (by decide)

private def p3547612 : Perm (Fin 7) := mkPerm (![2,4,3,6,5,0,1]) (![5,6,0,2,1,4,3]) (by decide) (by decide)

private def p3571264 : Perm (Fin 7) := mkPerm (![2,4,6,0,1,5,3]) (![3,4,0,6,1,5,2]) (by decide) (by decide)

private theorem rp3571264 : Reached p3571264 := .tiles ⟨2,5,6,by decide⟩ ⟨fun _ => false,![((1,0),0),((1,1),0),((1,2),0),((0,2),0),((0,2),1),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p3572164 : Perm (Fin 7) := mkPerm (![2,4,6,1,0,5,3]) (![4,3,0,6,1,5,2]) (by decide) (by decide)

private def p3572461 : Perm (Fin 7) := mkPerm (![2,4,6,1,3,5,0]) (![6,3,0,4,1,5,2]) (by decide) (by decide)

private def p3572614 : Perm (Fin 7) := mkPerm (![2,4,6,1,5,0,3]) (![5,3,0,6,1,4,2]) (by decide) (by decide)

private def p3574126 : Perm (Fin 7) := mkPerm (![2,4,6,3,0,1,5]) (![4,5,0,3,1,6,2]) (by decide) (by decide)

private def p3574612 : Perm (Fin 7) := mkPerm (![2,4,6,3,5,0,1]) (![5,6,0,3,1,4,2]) (by decide) (by decide)

private def p3576124 : Perm (Fin 7) := mkPerm (![2,4,6,5,0,1,3]) (![4,5,0,6,1,3,2]) (by decide) (by decide)

private def p3612754 : Perm (Fin 7) := mkPerm (![2,5,0,1,6,4,3]) (![2,3,0,6,5,1,4]) (by decide) (by decide)

private def p3615274 : Perm (Fin 7) := mkPerm (![2,5,0,4,1,6,3]) (![2,4,0,6,3,1,5]) (by decide) (by decide)

private def p3617452 : Perm (Fin 7) := mkPerm (![2,5,0,6,3,4,1]) (![2,6,0,4,5,1,3]) (by decide) (by decide)

private def p3621547 : Perm (Fin 7) := mkPerm (![2,5,1,0,4,3,6]) (![3,2,0,5,4,1,6]) (by decide) (by decide)

private def p3621574 : Perm (Fin 7) := mkPerm (![2,5,1,0,4,6,3]) (![3,2,0,6,4,1,5]) (by decide) (by decide)

private def p3621745 : Perm (Fin 7) := mkPerm (![2,5,1,0,6,3,4]) (![3,2,0,5,6,1,4]) (by decide) (by decide)

private def p5267134 : Perm (Fin 7) := mkPerm (![4,1,5,6,0,2,3]) (![4,1,5,6,0,2,3]) (by decide) (by decide)

private theorem rp5267134 : Reached p5267134 := .tiles ⟨0,1,4,by decide⟩ ⟨fun _ => false,![((5,0),0),((4,0),0),((5,1),0),((5,1),1),((4,1),0),((4,2),0),((4,2),1)],by decide,by decide⟩

private def p3621754 : Perm (Fin 7) := mkPerm (![2,5,1,0,6,4,3]) (![3,2,0,6,5,1,4]) (by decide) (by decide)

private theorem rp3621754 : Reached p3621754 := rename (Reached.reflect (rp5267134)) (by decide)

private def p3625147 : Perm (Fin 7) := mkPerm (![2,5,1,4,0,3,6]) (![4,2,0,5,3,1,6]) (by decide) (by decide)

private def p3627145 : Perm (Fin 7) := mkPerm (![2,5,1,6,0,3,4]) (![4,2,0,5,6,1,3]) (by decide) (by decide)

private def p3627154 : Perm (Fin 7) := mkPerm (![2,5,1,6,0,4,3]) (![4,2,0,6,5,1,3]) (by decide) (by decide)

private def p3627451 : Perm (Fin 7) := mkPerm (![2,5,1,6,3,4,0]) (![6,2,0,4,5,1,3]) (by decide) (by decide)

private def p3641275 : Perm (Fin 7) := mkPerm (![2,5,3,0,1,6,4]) (![3,4,0,2,6,1,5]) (by decide) (by decide)

private def p3647512 : Perm (Fin 7) := mkPerm (![2,5,3,6,4,0,1]) (![5,6,0,2,4,1,3]) (by decide) (by decide)

private def p3651274 : Perm (Fin 7) := mkPerm (![2,5,4,0,1,6,3]) (![3,4,0,6,2,1,5]) (by decide) (by decide)

private def p3657124 : Perm (Fin 7) := mkPerm (![2,5,4,6,0,1,3]) (![4,5,0,6,2,1,3]) (by decide) (by decide)

private def p3671452 : Perm (Fin 7) := mkPerm (![2,5,6,0,3,4,1]) (![3,6,0,4,5,1,2]) (by decide) (by decide)

private def p3671524 : Perm (Fin 7) := mkPerm (![2,5,6,0,4,1,3]) (![3,5,0,6,4,1,2]) (by decide) (by decide)

private def p3672415 : Perm (Fin 7) := mkPerm (![2,5,6,1,3,0,4]) (![5,3,0,4,6,1,2]) (by decide) (by decide)

private def p3672451 : Perm (Fin 7) := mkPerm (![2,5,6,1,3,4,0]) (![6,3,0,4,5,1,2]) (by decide) (by decide)

private def p3674125 : Perm (Fin 7) := mkPerm (![2,5,6,3,0,1,4]) (![4,5,0,3,6,1,2]) (by decide) (by decide)

private def p3674152 : Perm (Fin 7) := mkPerm (![2,5,6,3,0,4,1]) (![4,6,0,3,5,1,2]) (by decide) (by decide)

private def p3674512 : Perm (Fin 7) := mkPerm (![2,5,6,3,4,0,1]) (![5,6,0,3,4,1,2]) (by decide) (by decide)

private def p3675124 : Perm (Fin 7) := mkPerm (![2,5,6,4,0,1,3]) (![4,5,0,6,3,1,2]) (by decide) (by decide)

private def p3715624 : Perm (Fin 7) := mkPerm (![2,6,0,4,5,1,3]) (![2,5,0,6,3,4,1]) (by decide) (by decide)

private def p3721465 : Perm (Fin 7) := mkPerm (![2,6,1,0,3,5,4]) (![3,2,0,4,6,5,1]) (by decide) (by decide)

private def p3721546 : Perm (Fin 7) := mkPerm (![2,6,1,0,4,3,5]) (![3,2,0,5,4,6,1]) (by decide) (by decide)

private def p3721564 : Perm (Fin 7) := mkPerm (![2,6,1,0,4,5,3]) (![3,2,0,6,4,5,1]) (by decide) (by decide)

private def p3721645 : Perm (Fin 7) := mkPerm (![2,6,1,0,5,3,4]) (![3,2,0,5,6,4,1]) (by decide) (by decide)

private def p3724165 : Perm (Fin 7) := mkPerm (![2,6,1,3,0,5,4]) (![4,2,0,3,6,5,1]) (by decide) (by decide)

private def p3725146 : Perm (Fin 7) := mkPerm (![2,6,1,4,0,3,5]) (![4,2,0,5,3,6,1]) (by decide) (by decide)

private def p3741265 : Perm (Fin 7) := mkPerm (![2,6,3,0,1,5,4]) (![3,4,0,2,6,5,1]) (by decide) (by decide)

private def p3746125 : Perm (Fin 7) := mkPerm (![2,6,3,5,0,1,4]) (![4,5,0,2,6,3,1]) (by decide) (by decide)

private def p3756124 : Perm (Fin 7) := mkPerm (![2,6,4,5,0,1,3]) (![4,5,0,6,2,3,1]) (by decide) (by decide)

private def p4132765 : Perm (Fin 7) := mkPerm (![3,0,2,1,6,5,4]) (![1,3,2,0,6,5,4]) (by decide) (by decide)

private def p4137265 : Perm (Fin 7) := mkPerm (![3,0,2,6,1,5,4]) (![1,4,2,0,6,5,3]) (by decide) (by decide)

private def p4137625 : Perm (Fin 7) := mkPerm (![3,0,2,6,5,1,4]) (![1,5,2,0,6,4,3]) (by decide) (by decide)

private def p4153276 : Perm (Fin 7) := mkPerm (![3,0,4,2,1,6,5]) (![1,4,3,0,2,6,5]) (by decide) (by decide)

private def p4153726 : Perm (Fin 7) := mkPerm (![3,0,4,2,6,1,5]) (![1,5,3,0,2,6,4]) (by decide) (by decide)

private def p4153762 : Perm (Fin 7) := mkPerm (![3,0,4,2,6,5,1]) (![1,6,3,0,2,5,4]) (by decide) (by decide)

private def p4157623 : Perm (Fin 7) := mkPerm (![3,0,4,6,5,1,2]) (![1,5,6,0,2,4,3]) (by decide) (by decide)

private def p4163725 : Perm (Fin 7) := mkPerm (![3,0,5,2,6,1,4]) (![1,5,3,0,6,2,4]) (by decide) (by decide)

private def p4165723 : Perm (Fin 7) := mkPerm (![3,0,5,4,6,1,2]) (![1,5,6,0,3,2,4]) (by decide) (by decide)

private def p4167253 : Perm (Fin 7) := mkPerm (![3,0,5,6,1,4,2]) (![1,4,6,0,5,2,3]) (by decide) (by decide)

private def p4167325 : Perm (Fin 7) := mkPerm (![3,0,5,6,2,1,4]) (![1,5,4,0,6,2,3]) (by decide) (by decide)

private def p4167523 : Perm (Fin 7) := mkPerm (![3,0,5,6,4,1,2]) (![1,5,6,0,4,2,3]) (by decide) (by decide)

private def p4173265 : Perm (Fin 7) := mkPerm (![3,0,6,2,1,5,4]) (![1,4,3,0,6,5,2]) (by decide) (by decide)

private def p4175623 : Perm (Fin 7) := mkPerm (![3,0,6,4,5,1,2]) (![1,5,6,0,3,4,2]) (by decide) (by decide)

private def p4213765 : Perm (Fin 7) := mkPerm (![3,1,0,2,6,5,4]) (![2,1,3,0,6,5,4]) (by decide) (by decide)

private def p4215376 : Perm (Fin 7) := mkPerm (![3,1,0,4,2,6,5]) (![2,1,4,0,3,6,5]) (by decide) (by decide)

private def p4215763 : Perm (Fin 7) := mkPerm (![3,1,0,4,6,5,2]) (![2,1,6,0,3,5,4]) (by decide) (by decide)

private def p4216573 : Perm (Fin 7) := mkPerm (![3,1,0,5,4,6,2]) (![2,1,6,0,4,3,5]) (by decide) (by decide)

private def p4216753 : Perm (Fin 7) := mkPerm (![3,1,0,5,6,4,2]) (![2,1,6,0,5,3,4]) (by decide) (by decide)

private def p4217536 : Perm (Fin 7) := mkPerm (![3,1,0,6,4,2,5]) (![2,1,5,0,4,6,3]) (by decide) (by decide)

private def p4217563 : Perm (Fin 7) := mkPerm (![3,1,0,6,4,5,2]) (![2,1,6,0,4,5,3]) (by decide) (by decide)

private def p4217635 : Perm (Fin 7) := mkPerm (![3,1,0,6,5,2,4]) (![2,1,5,0,6,4,3]) (by decide) (by decide)

private def p4231765 : Perm (Fin 7) := mkPerm (![3,1,2,0,6,5,4]) (![3,1,2,0,6,5,4]) (by decide) (by decide)

private def p4237165 : Perm (Fin 7) := mkPerm (![3,1,2,6,0,5,4]) (![4,1,2,0,6,5,3]) (by decide) (by decide)

private def p4237615 : Perm (Fin 7) := mkPerm (![3,1,2,6,5,0,4]) (![5,1,2,0,6,4,3]) (by decide) (by decide)

private def p4251376 : Perm (Fin 7) := mkPerm (![3,1,4,0,2,6,5]) (![3,1,4,0,2,6,5]) (by decide) (by decide)

private def p4251736 : Perm (Fin 7) := mkPerm (![3,1,4,0,6,2,5]) (![3,1,5,0,2,6,4]) (by decide) (by decide)

private def p4251763 : Perm (Fin 7) := mkPerm (![3,1,4,0,6,5,2]) (![3,1,6,0,2,5,4]) (by decide) (by decide)

private def p4253176 : Perm (Fin 7) := mkPerm (![3,1,4,2,0,6,5]) (![4,1,3,0,2,6,5]) (by decide) (by decide)

private def p4253716 : Perm (Fin 7) := mkPerm (![3,1,4,2,6,0,5]) (![5,1,3,0,2,6,4]) (by decide) (by decide)

private def p4253761 : Perm (Fin 7) := mkPerm (![3,1,4,2,6,5,0]) (![6,1,3,0,2,5,4]) (by decide) (by decide)

private def p4257613 : Perm (Fin 7) := mkPerm (![3,1,4,6,5,0,2]) (![5,1,6,0,2,4,3]) (by decide) (by decide)

private def p4261375 : Perm (Fin 7) := mkPerm (![3,1,5,0,2,6,4]) (![3,1,4,0,6,2,5]) (by decide) (by decide)

private def p4261735 : Perm (Fin 7) := mkPerm (![3,1,5,0,6,2,4]) (![3,1,5,0,6,2,4]) (by decide) (by decide)

private def p4265137 : Perm (Fin 7) := mkPerm (![3,1,5,4,0,2,6]) (![4,1,5,0,3,2,6]) (by decide) (by decide)

private def p4265173 : Perm (Fin 7) := mkPerm (![3,1,5,4,0,6,2]) (![4,1,6,0,3,2,5]) (by decide) (by decide)

private def p4265713 : Perm (Fin 7) := mkPerm (![3,1,5,4,6,0,2]) (![5,1,6,0,3,2,4]) (by decide) (by decide)

private def p4267135 : Perm (Fin 7) := mkPerm (![3,1,5,6,0,2,4]) (![4,1,5,0,6,2,3]) (by decide) (by decide)

private def p4267351 : Perm (Fin 7) := mkPerm (![3,1,5,6,2,4,0]) (![6,1,4,0,5,2,3]) (by decide) (by decide)

private def p4271365 : Perm (Fin 7) := mkPerm (![3,1,6,0,2,5,4]) (![3,1,4,0,6,5,2]) (by decide) (by decide)

private def p4276135 : Perm (Fin 7) := mkPerm (![3,1,6,5,0,2,4]) (![4,1,5,0,6,3,2]) (by decide) (by decide)

private def p4312765 : Perm (Fin 7) := mkPerm (![3,2,0,1,6,5,4]) (![2,3,1,0,6,5,4]) (by decide) (by decide)

private def p4315276 : Perm (Fin 7) := mkPerm (![3,2,0,4,1,6,5]) (![2,4,1,0,3,6,5]) (by decide) (by decide)

private def p4315762 : Perm (Fin 7) := mkPerm (![3,2,0,4,6,5,1]) (![2,6,1,0,3,5,4]) (by decide) (by decide)

private def p4316275 : Perm (Fin 7) := mkPerm (![3,2,0,5,1,6,4]) (![2,4,1,0,6,3,5]) (by decide) (by decide)

private def p4316527 : Perm (Fin 7) := mkPerm (![3,2,0,5,4,1,6]) (![2,5,1,0,4,3,6]) (by decide) (by decide)

private def p4316572 : Perm (Fin 7) := mkPerm (![3,2,0,5,4,6,1]) (![2,6,1,0,4,3,5]) (by decide) (by decide)

private def p4316725 : Perm (Fin 7) := mkPerm (![3,2,0,5,6,1,4]) (![2,5,1,0,6,3,4]) (by decide) (by decide)

private def p4316752 : Perm (Fin 7) := mkPerm (![3,2,0,5,6,4,1]) (![2,6,1,0,5,3,4]) (by decide) (by decide)

private def p4317265 : Perm (Fin 7) := mkPerm (![3,2,0,6,1,5,4]) (![2,4,1,0,6,5,3]) (by decide) (by decide)

private def p4317526 : Perm (Fin 7) := mkPerm (![3,2,0,6,4,1,5]) (![2,5,1,0,4,6,3]) (by decide) (by decide)

private def p4317562 : Perm (Fin 7) := mkPerm (![3,2,0,6,4,5,1]) (![2,6,1,0,4,5,3]) (by decide) (by decide)

private def p4317625 : Perm (Fin 7) := mkPerm (![3,2,0,6,5,1,4]) (![2,5,1,0,6,4,3]) (by decide) (by decide)

private def p4351276 : Perm (Fin 7) := mkPerm (![3,2,4,0,1,6,5]) (![3,4,1,0,2,6,5]) (by decide) (by decide)

private def p4351762 : Perm (Fin 7) := mkPerm (![3,2,4,0,6,5,1]) (![3,6,1,0,2,5,4]) (by decide) (by decide)

private def p4357126 : Perm (Fin 7) := mkPerm (![3,2,4,6,0,1,5]) (![4,5,1,0,2,6,3]) (by decide) (by decide)

private def p4357162 : Perm (Fin 7) := mkPerm (![3,2,4,6,0,5,1]) (![4,6,1,0,2,5,3]) (by decide) (by decide)

private def p4357612 : Perm (Fin 7) := mkPerm (![3,2,4,6,5,0,1]) (![5,6,1,0,2,4,3]) (by decide) (by decide)

private def p4361275 : Perm (Fin 7) := mkPerm (![3,2,5,0,1,6,4]) (![3,4,1,0,6,2,5]) (by decide) (by decide)

private def p4361527 : Perm (Fin 7) := mkPerm (![3,2,5,0,4,1,6]) (![3,5,1,0,4,2,6]) (by decide) (by decide)

private def p4361752 : Perm (Fin 7) := mkPerm (![3,2,5,0,6,4,1]) (![3,6,1,0,5,2,4]) (by decide) (by decide)

private def p4365127 : Perm (Fin 7) := mkPerm (![3,2,5,4,0,1,6]) (![4,5,1,0,3,2,6]) (by decide) (by decide)

private def p4365172 : Perm (Fin 7) := mkPerm (![3,2,5,4,0,6,1]) (![4,6,1,0,3,2,5]) (by decide) (by decide)

private def p4365712 : Perm (Fin 7) := mkPerm (![3,2,5,4,6,0,1]) (![5,6,1,0,3,2,4]) (by decide) (by decide)

private def p4367152 : Perm (Fin 7) := mkPerm (![3,2,5,6,0,4,1]) (![4,6,1,0,5,2,3]) (by decide) (by decide)

private def p4367512 : Perm (Fin 7) := mkPerm (![3,2,5,6,4,0,1]) (![5,6,1,0,4,2,3]) (by decide) (by decide)

private def p4371562 : Perm (Fin 7) := mkPerm (![3,2,6,0,4,5,1]) (![3,6,1,0,4,5,2]) (by decide) (by decide)

private def p4371625 : Perm (Fin 7) := mkPerm (![3,2,6,0,5,1,4]) (![3,5,1,0,6,4,2]) (by decide) (by decide)

private def p4375126 : Perm (Fin 7) := mkPerm (![3,2,6,4,0,1,5]) (![4,5,1,0,3,6,2]) (by decide) (by decide)

private def p4375162 : Perm (Fin 7) := mkPerm (![3,2,6,4,0,5,1]) (![4,6,1,0,3,5,2]) (by decide) (by decide)

private def p4375612 : Perm (Fin 7) := mkPerm (![3,2,6,4,5,0,1]) (![5,6,1,0,3,4,2]) (by decide) (by decide)

private def p4513276 : Perm (Fin 7) := mkPerm (![3,4,0,2,1,6,5]) (![2,4,3,0,1,6,5]) (by decide) (by decide)

private def p4513762 : Perm (Fin 7) := mkPerm (![3,4,0,2,6,5,1]) (![2,6,3,0,1,5,4]) (by decide) (by decide)

private def p4517263 : Perm (Fin 7) := mkPerm (![3,4,0,6,1,5,2]) (![2,4,6,0,1,5,3]) (by decide) (by decide)

private def p4521376 : Perm (Fin 7) := mkPerm (![3,4,1,0,2,6,5]) (![3,2,4,0,1,6,5]) (by decide) (by decide)

private def p4521736 : Perm (Fin 7) := mkPerm (![3,4,1,0,6,2,5]) (![3,2,5,0,1,6,4]) (by decide) (by decide)

private def p4523176 : Perm (Fin 7) := mkPerm (![3,4,1,2,0,6,5]) (![4,2,3,0,1,6,5]) (by decide) (by decide)

private def p4523716 : Perm (Fin 7) := mkPerm (![3,4,1,2,6,0,5]) (![5,2,3,0,1,6,4]) (by decide) (by decide)

private def p4523761 : Perm (Fin 7) := mkPerm (![3,4,1,2,6,5,0]) (![6,2,3,0,1,5,4]) (by decide) (by decide)

private def p4527136 : Perm (Fin 7) := mkPerm (![3,4,1,6,0,2,5]) (![4,2,5,0,1,6,3]) (by decide) (by decide)

private def p4527361 : Perm (Fin 7) := mkPerm (![3,4,1,6,2,5,0]) (![6,2,4,0,1,5,3]) (by decide) (by decide)

private def p4527613 : Perm (Fin 7) := mkPerm (![3,4,1,6,5,0,2]) (![5,2,6,0,1,4,3]) (by decide) (by decide)

private def p4531276 : Perm (Fin 7) := mkPerm (![3,4,2,0,1,6,5]) (![3,4,2,0,1,6,5]) (by decide) (by decide)

private def p4531726 : Perm (Fin 7) := mkPerm (![3,4,2,0,6,1,5]) (![3,5,2,0,1,6,4]) (by decide) (by decide)

private def p4531762 : Perm (Fin 7) := mkPerm (![3,4,2,0,6,5,1]) (![3,6,2,0,1,5,4]) (by decide) (by decide)

private def p4537126 : Perm (Fin 7) := mkPerm (![3,4,2,6,0,1,5]) (![4,5,2,0,1,6,3]) (by decide) (by decide)

private def p4537612 : Perm (Fin 7) := mkPerm (![3,4,2,6,5,0,1]) (![5,6,2,0,1,4,3]) (by decide) (by decide)

private def p4571263 : Perm (Fin 7) := mkPerm (![3,4,6,0,1,5,2]) (![3,4,6,0,1,5,2]) (by decide) (by decide)

private def p4571326 : Perm (Fin 7) := mkPerm (![3,4,6,0,2,1,5]) (![3,5,4,0,1,6,2]) (by decide) (by decide)

private def p4571362 : Perm (Fin 7) := mkPerm (![3,4,6,0,2,5,1]) (![3,6,4,0,1,5,2]) (by decide) (by decide)

private def p4571623 : Perm (Fin 7) := mkPerm (![3,4,6,0,5,1,2]) (![3,5,6,0,1,4,2]) (by decide) (by decide)

private def p4572136 : Perm (Fin 7) := mkPerm (![3,4,6,1,0,2,5]) (![4,3,5,0,1,6,2]) (by decide) (by decide)

private def p4572163 : Perm (Fin 7) := mkPerm (![3,4,6,1,0,5,2]) (![4,3,6,0,1,5,2]) (by decide) (by decide)

private def p4572361 : Perm (Fin 7) := mkPerm (![3,4,6,1,2,5,0]) (![6,3,4,0,1,5,2]) (by decide) (by decide)

private def p4572613 : Perm (Fin 7) := mkPerm (![3,4,6,1,5,0,2]) (![5,3,6,0,1,4,2]) (by decide) (by decide)

private def p4573126 : Perm (Fin 7) := mkPerm (![3,4,6,2,0,1,5]) (![4,5,3,0,1,6,2]) (by decide) (by decide)

private def p4573612 : Perm (Fin 7) := mkPerm (![3,4,6,2,5,0,1]) (![5,6,3,0,1,4,2]) (by decide) (by decide)

private def p4576123 : Perm (Fin 7) := mkPerm (![3,4,6,5,0,1,2]) (![4,5,6,0,1,3,2]) (by decide) (by decide)

private def p4612753 : Perm (Fin 7) := mkPerm (![3,5,0,1,6,4,2]) (![2,3,6,0,5,1,4]) (by decide) (by decide)

private def p4617523 : Perm (Fin 7) := mkPerm (![3,5,0,6,4,1,2]) (![2,5,6,0,4,1,3]) (by decide) (by decide)

private def p4621537 : Perm (Fin 7) := mkPerm (![3,5,1,0,4,2,6]) (![3,2,5,0,4,1,6]) (by decide) (by decide)

private def p4621753 : Perm (Fin 7) := mkPerm (![3,5,1,0,6,4,2]) (![3,2,6,0,5,1,4]) (by decide) (by decide)

private def p4623175 : Perm (Fin 7) := mkPerm (![3,5,1,2,0,6,4]) (![4,2,3,0,6,1,5]) (by decide) (by decide)

private def p4623715 : Perm (Fin 7) := mkPerm (![3,5,1,2,6,0,4]) (![5,2,3,0,6,1,4]) (by decide) (by decide)

private def p4623751 : Perm (Fin 7) := mkPerm (![3,5,1,2,6,4,0]) (![6,2,3,0,5,1,4]) (by decide) (by decide)

private def p4627153 : Perm (Fin 7) := mkPerm (![3,5,1,6,0,4,2]) (![4,2,6,0,5,1,3]) (by decide) (by decide)

private def p4627513 : Perm (Fin 7) := mkPerm (![3,5,1,6,4,0,2]) (![5,2,6,0,4,1,3]) (by decide) (by decide)

private def p4631275 : Perm (Fin 7) := mkPerm (![3,5,2,0,1,6,4]) (![3,4,2,0,6,1,5]) (by decide) (by decide)

private def p4635127 : Perm (Fin 7) := mkPerm (![3,5,2,4,0,1,6]) (![4,5,2,0,3,1,6]) (by decide) (by decide)

private def p4635172 : Perm (Fin 7) := mkPerm (![3,5,2,4,0,6,1]) (![4,6,2,0,3,1,5]) (by decide) (by decide)

private def p4635712 : Perm (Fin 7) := mkPerm (![3,5,2,4,6,0,1]) (![5,6,2,0,3,1,4]) (by decide) (by decide)

private def p4637125 : Perm (Fin 7) := mkPerm (![3,5,2,6,0,1,4]) (![4,5,2,0,6,1,3]) (by decide) (by decide)

private def p4637152 : Perm (Fin 7) := mkPerm (![3,5,2,6,0,4,1]) (![4,6,2,0,5,1,3]) (by decide) (by decide)

private def p4637512 : Perm (Fin 7) := mkPerm (![3,5,2,6,4,0,1]) (![5,6,2,0,4,1,3]) (by decide) (by decide)

private def p4651273 : Perm (Fin 7) := mkPerm (![3,5,4,0,1,6,2]) (![3,4,6,0,2,1,5]) (by decide) (by decide)

private def p4651723 : Perm (Fin 7) := mkPerm (![3,5,4,0,6,1,2]) (![3,5,6,0,2,1,4]) (by decide) (by decide)

private def p4657123 : Perm (Fin 7) := mkPerm (![3,5,4,6,0,1,2]) (![4,5,6,0,2,1,3]) (by decide) (by decide)

private def p4671253 : Perm (Fin 7) := mkPerm (![3,5,6,0,1,4,2]) (![3,4,6,0,5,1,2]) (by decide) (by decide)

private def p4671325 : Perm (Fin 7) := mkPerm (![3,5,6,0,2,1,4]) (![3,5,4,0,6,1,2]) (by decide) (by decide)

private def p4671352 : Perm (Fin 7) := mkPerm (![3,5,6,0,2,4,1]) (![3,6,4,0,5,1,2]) (by decide) (by decide)

private def p4671523 : Perm (Fin 7) := mkPerm (![3,5,6,0,4,1,2]) (![3,5,6,0,4,1,2]) (by decide) (by decide)

private def p4672135 : Perm (Fin 7) := mkPerm (![3,5,6,1,0,2,4]) (![4,3,5,0,6,1,2]) (by decide) (by decide)

private def p4672153 : Perm (Fin 7) := mkPerm (![3,5,6,1,0,4,2]) (![4,3,6,0,5,1,2]) (by decide) (by decide)

private def p4672513 : Perm (Fin 7) := mkPerm (![3,5,6,1,4,0,2]) (![5,3,6,0,4,1,2]) (by decide) (by decide)

private def p4673512 : Perm (Fin 7) := mkPerm (![3,5,6,2,4,0,1]) (![5,6,3,0,4,1,2]) (by decide) (by decide)

private def p4675123 : Perm (Fin 7) := mkPerm (![3,5,6,4,0,1,2]) (![4,5,6,0,3,1,2]) (by decide) (by decide)

private def p4713265 : Perm (Fin 7) := mkPerm (![3,6,0,2,1,5,4]) (![2,4,3,0,6,5,1]) (by decide) (by decide)

private def p4715623 : Perm (Fin 7) := mkPerm (![3,6,0,4,5,1,2]) (![2,5,6,0,3,4,1]) (by decide) (by decide)

private def p4721365 : Perm (Fin 7) := mkPerm (![3,6,1,0,2,5,4]) (![3,2,4,0,6,5,1]) (by decide) (by decide)

private def p4721563 : Perm (Fin 7) := mkPerm (![3,6,1,0,4,5,2]) (![3,2,6,0,4,5,1]) (by decide) (by decide)

private def p4721635 : Perm (Fin 7) := mkPerm (![3,6,1,0,5,2,4]) (![3,2,5,0,6,4,1]) (by decide) (by decide)

private def p4723165 : Perm (Fin 7) := mkPerm (![3,6,1,2,0,5,4]) (![4,2,3,0,6,5,1]) (by decide) (by decide)

private def p4725163 : Perm (Fin 7) := mkPerm (![3,6,1,4,0,5,2]) (![4,2,6,0,3,5,1]) (by decide) (by decide)

private def p4725613 : Perm (Fin 7) := mkPerm (![3,6,1,4,5,0,2]) (![5,2,6,0,3,4,1]) (by decide) (by decide)

private def p4726135 : Perm (Fin 7) := mkPerm (![3,6,1,5,0,2,4]) (![4,2,5,0,6,3,1]) (by decide) (by decide)

private def p4731265 : Perm (Fin 7) := mkPerm (![3,6,2,0,1,5,4]) (![3,4,2,0,6,5,1]) (by decide) (by decide)

private def p4735126 : Perm (Fin 7) := mkPerm (![3,6,2,4,0,1,5]) (![4,5,2,0,3,6,1]) (by decide) (by decide)

private def p4735162 : Perm (Fin 7) := mkPerm (![3,6,2,4,0,5,1]) (![4,6,2,0,3,5,1]) (by decide) (by decide)

private def p4735612 : Perm (Fin 7) := mkPerm (![3,6,2,4,5,0,1]) (![5,6,2,0,3,4,1]) (by decide) (by decide)

private def p4751263 : Perm (Fin 7) := mkPerm (![3,6,4,0,1,5,2]) (![3,4,6,0,2,5,1]) (by decide) (by decide)

private def p4751623 : Perm (Fin 7) := mkPerm (![3,6,4,0,5,1,2]) (![3,5,6,0,2,4,1]) (by decide) (by decide)

private def p4756123 : Perm (Fin 7) := mkPerm (![3,6,4,5,0,1,2]) (![4,5,6,0,2,3,1]) (by decide) (by decide)

private def p5132764 : Perm (Fin 7) := mkPerm (![4,0,2,1,6,5,3]) (![1,3,2,6,0,5,4]) (by decide) (by decide)

private def p5142763 : Perm (Fin 7) := mkPerm (![4,0,3,1,6,5,2]) (![1,3,6,2,0,5,4]) (by decide) (by decide)

private def p5147623 : Perm (Fin 7) := mkPerm (![4,0,3,6,5,1,2]) (![1,5,6,2,0,4,3]) (by decide) (by decide)

private def p5163742 : Perm (Fin 7) := mkPerm (![4,0,5,2,6,3,1]) (![1,6,3,5,0,2,4]) (by decide) (by decide)

private def p5167243 : Perm (Fin 7) := mkPerm (![4,0,5,6,1,3,2]) (![1,4,6,5,0,2,3]) (by decide) (by decide)

private def p5167324 : Perm (Fin 7) := mkPerm (![4,0,5,6,2,1,3]) (![1,5,4,6,0,2,3]) (by decide) (by decide)

private def p5167342 : Perm (Fin 7) := mkPerm (![4,0,5,6,2,3,1]) (![1,6,4,5,0,2,3]) (by decide) (by decide)

private def p5173264 : Perm (Fin 7) := mkPerm (![4,0,6,2,1,5,3]) (![1,4,3,6,0,5,2]) (by decide) (by decide)

private def p5213764 : Perm (Fin 7) := mkPerm (![4,1,0,2,6,5,3]) (![2,1,3,6,0,5,4]) (by decide) (by decide)

private def p5214376 : Perm (Fin 7) := mkPerm (![4,1,0,3,2,6,5]) (![2,1,4,3,0,6,5]) (by decide) (by decide)

private def p5214736 : Perm (Fin 7) := mkPerm (![4,1,0,3,6,2,5]) (![2,1,5,3,0,6,4]) (by decide) (by decide)

private def p5214763 : Perm (Fin 7) := mkPerm (![4,1,0,3,6,5,2]) (![2,1,6,3,0,5,4]) (by decide) (by decide)

private def p5216437 : Perm (Fin 7) := mkPerm (![4,1,0,5,3,2,6]) (![2,1,5,4,0,3,6]) (by decide) (by decide)

private def p5216473 : Perm (Fin 7) := mkPerm (![4,1,0,5,3,6,2]) (![2,1,6,4,0,3,5]) (by decide) (by decide)

private def p5217364 : Perm (Fin 7) := mkPerm (![4,1,0,6,2,5,3]) (![2,1,4,6,0,5,3]) (by decide) (by decide)

private def p5217436 : Perm (Fin 7) := mkPerm (![4,1,0,6,3,2,5]) (![2,1,5,4,0,6,3]) (by decide) (by decide)

private def p5231764 : Perm (Fin 7) := mkPerm (![4,1,2,0,6,5,3]) (![3,1,2,6,0,5,4]) (by decide) (by decide)

private def p5237614 : Perm (Fin 7) := mkPerm (![4,1,2,6,5,0,3]) (![5,1,2,6,0,4,3]) (by decide) (by decide)

private def p5241376 : Perm (Fin 7) := mkPerm (![4,1,3,0,2,6,5]) (![3,1,4,2,0,6,5]) (by decide) (by decide)

private def p5247613 : Perm (Fin 7) := mkPerm (![4,1,3,6,5,0,2]) (![5,1,6,2,0,4,3]) (by decide) (by decide)

private def p5261437 : Perm (Fin 7) := mkPerm (![4,1,5,0,3,2,6]) (![3,1,5,4,0,2,6]) (by decide) (by decide)

private def p5261734 : Perm (Fin 7) := mkPerm (![4,1,5,0,6,2,3]) (![3,1,5,6,0,2,4]) (by decide) (by decide)

private def p5261743 : Perm (Fin 7) := mkPerm (![4,1,5,0,6,3,2]) (![3,1,6,5,0,2,4]) (by decide) (by decide)

private def p5263741 : Perm (Fin 7) := mkPerm (![4,1,5,2,6,3,0]) (![6,1,3,5,0,2,4]) (by decide) (by decide)

private def p5267143 : Perm (Fin 7) := mkPerm (![4,1,5,6,0,3,2]) (![4,1,6,5,0,2,3]) (by decide) (by decide)

private def p5267314 : Perm (Fin 7) := mkPerm (![4,1,5,6,2,0,3]) (![5,1,4,6,0,2,3]) (by decide) (by decide)

private def p5267341 : Perm (Fin 7) := mkPerm (![4,1,5,6,2,3,0]) (![6,1,4,5,0,2,3]) (by decide) (by decide)

private def p5271436 : Perm (Fin 7) := mkPerm (![4,1,6,0,3,2,5]) (![3,1,5,4,0,6,2]) (by decide) (by decide)

private def p5273614 : Perm (Fin 7) := mkPerm (![4,1,6,2,5,0,3]) (![5,1,3,6,0,4,2]) (by decide) (by decide)

private def p5276134 : Perm (Fin 7) := mkPerm (![4,1,6,5,0,2,3]) (![4,1,5,6,0,3,2]) (by decide) (by decide)

private def p5312764 : Perm (Fin 7) := mkPerm (![4,2,0,1,6,5,3]) (![2,3,1,6,0,5,4]) (by decide) (by decide)

private def p5314276 : Perm (Fin 7) := mkPerm (![4,2,0,3,1,6,5]) (![2,4,1,3,0,6,5]) (by decide) (by decide)

private def p5314762 : Perm (Fin 7) := mkPerm (![4,2,0,3,6,5,1]) (![2,6,1,3,0,5,4]) (by decide) (by decide)

private def p5316274 : Perm (Fin 7) := mkPerm (![4,2,0,5,1,6,3]) (![2,4,1,6,0,3,5]) (by decide) (by decide)

private def p5316427 : Perm (Fin 7) := mkPerm (![4,2,0,5,3,1,6]) (![2,5,1,4,0,3,6]) (by decide) (by decide)

private def p5316472 : Perm (Fin 7) := mkPerm (![4,2,0,5,3,6,1]) (![2,6,1,4,0,3,5]) (by decide) (by decide)

private def p5316724 : Perm (Fin 7) := mkPerm (![4,2,0,5,6,1,3]) (![2,5,1,6,0,3,4]) (by decide) (by decide)

private def p5317624 : Perm (Fin 7) := mkPerm (![4,2,0,6,5,1,3]) (![2,5,1,6,0,4,3]) (by decide) (by decide)

private def p5341276 : Perm (Fin 7) := mkPerm (![4,2,3,0,1,6,5]) (![3,4,1,2,0,6,5]) (by decide) (by decide)

private def p5341726 : Perm (Fin 7) := mkPerm (![4,2,3,0,6,1,5]) (![3,5,1,2,0,6,4]) (by decide) (by decide)

private def p5341762 : Perm (Fin 7) := mkPerm (![4,2,3,0,6,5,1]) (![3,6,1,2,0,5,4]) (by decide) (by decide)

private def p5347126 : Perm (Fin 7) := mkPerm (![4,2,3,6,0,1,5]) (![4,5,1,2,0,6,3]) (by decide) (by decide)

private def p5347612 : Perm (Fin 7) := mkPerm (![4,2,3,6,5,0,1]) (![5,6,1,2,0,4,3]) (by decide) (by decide)

private def p5361274 : Perm (Fin 7) := mkPerm (![4,2,5,0,1,6,3]) (![3,4,1,6,0,2,5]) (by decide) (by decide)

private def p5361742 : Perm (Fin 7) := mkPerm (![4,2,5,0,6,3,1]) (![3,6,1,5,0,2,4]) (by decide) (by decide)

private def p5364127 : Perm (Fin 7) := mkPerm (![4,2,5,3,0,1,6]) (![4,5,1,3,0,2,6]) (by decide) (by decide)

private def p5364172 : Perm (Fin 7) := mkPerm (![4,2,5,3,0,6,1]) (![4,6,1,3,0,2,5]) (by decide) (by decide)

private def p5364712 : Perm (Fin 7) := mkPerm (![4,2,5,3,6,0,1]) (![5,6,1,3,0,2,4]) (by decide) (by decide)

private def p5367124 : Perm (Fin 7) := mkPerm (![4,2,5,6,0,1,3]) (![4,5,1,6,0,2,3]) (by decide) (by decide)

private def p5367142 : Perm (Fin 7) := mkPerm (![4,2,5,6,0,3,1]) (![4,6,1,5,0,2,3]) (by decide) (by decide)

private def p5367412 : Perm (Fin 7) := mkPerm (![4,2,5,6,3,0,1]) (![5,6,1,4,0,2,3]) (by decide) (by decide)

private def p5371462 : Perm (Fin 7) := mkPerm (![4,2,6,0,3,5,1]) (![3,6,1,4,0,5,2]) (by decide) (by decide)

private def p5371624 : Perm (Fin 7) := mkPerm (![4,2,6,0,5,1,3]) (![3,5,1,6,0,4,2]) (by decide) (by decide)

private def p5374612 : Perm (Fin 7) := mkPerm (![4,2,6,3,5,0,1]) (![5,6,1,3,0,4,2]) (by decide) (by decide)

private def p5376124 : Perm (Fin 7) := mkPerm (![4,2,6,5,0,1,3]) (![4,5,1,6,0,3,2]) (by decide) (by decide)

private def p5461273 : Perm (Fin 7) := mkPerm (![4,3,5,0,1,6,2]) (![3,4,6,1,0,2,5]) (by decide) (by decide)

private def p5461723 : Perm (Fin 7) := mkPerm (![4,3,5,0,6,1,2]) (![3,5,6,1,0,2,4]) (by decide) (by decide)

private def p5467123 : Perm (Fin 7) := mkPerm (![4,3,5,6,0,1,2]) (![4,5,6,1,0,2,3]) (by decide) (by decide)

private def p5471623 : Perm (Fin 7) := mkPerm (![4,3,6,0,5,1,2]) (![3,5,6,1,0,4,2]) (by decide) (by decide)

private def p5476123 : Perm (Fin 7) := mkPerm (![4,3,6,5,0,1,2]) (![4,5,6,1,0,3,2]) (by decide) (by decide)

private def p5613274 : Perm (Fin 7) := mkPerm (![4,5,0,2,1,6,3]) (![2,4,3,6,0,1,5]) (by decide) (by decide)

private def p5613742 : Perm (Fin 7) := mkPerm (![4,5,0,2,6,3,1]) (![2,6,3,5,0,1,4]) (by decide) (by decide)

private def p5614273 : Perm (Fin 7) := mkPerm (![4,5,0,3,1,6,2]) (![2,4,6,3,0,1,5]) (by decide) (by decide)

private def p5614723 : Perm (Fin 7) := mkPerm (![4,5,0,3,6,1,2]) (![2,5,6,3,0,1,4]) (by decide) (by decide)

private def p5617243 : Perm (Fin 7) := mkPerm (![4,5,0,6,1,3,2]) (![2,4,6,5,0,1,3]) (by decide) (by decide)

private def p5617324 : Perm (Fin 7) := mkPerm (![4,5,0,6,2,1,3]) (![2,5,4,6,0,1,3]) (by decide) (by decide)

private def p5617342 : Perm (Fin 7) := mkPerm (![4,5,0,6,2,3,1]) (![2,6,4,5,0,1,3]) (by decide) (by decide)

private def p5617423 : Perm (Fin 7) := mkPerm (![4,5,0,6,3,1,2]) (![2,5,6,4,0,1,3]) (by decide) (by decide)

private def p5621374 : Perm (Fin 7) := mkPerm (![4,5,1,0,2,6,3]) (![3,2,4,6,0,1,5]) (by decide) (by decide)

private def p5621437 : Perm (Fin 7) := mkPerm (![4,5,1,0,3,2,6]) (![3,2,5,4,0,1,6]) (by decide) (by decide)

private def p5621473 : Perm (Fin 7) := mkPerm (![4,5,1,0,3,6,2]) (![3,2,6,4,0,1,5]) (by decide) (by decide)

private def p5623174 : Perm (Fin 7) := mkPerm (![4,5,1,2,0,6,3]) (![4,2,3,6,0,1,5]) (by decide) (by decide)

private def p5623714 : Perm (Fin 7) := mkPerm (![4,5,1,2,6,0,3]) (![5,2,3,6,0,1,4]) (by decide) (by decide)

private def p5623741 : Perm (Fin 7) := mkPerm (![4,5,1,2,6,3,0]) (![6,2,3,5,0,1,4]) (by decide) (by decide)

private def p5624137 : Perm (Fin 7) := mkPerm (![4,5,1,3,0,2,6]) (![4,2,5,3,0,1,6]) (by decide) (by decide)

private def p5624713 : Perm (Fin 7) := mkPerm (![4,5,1,3,6,0,2]) (![5,2,6,3,0,1,4]) (by decide) (by decide)

private def p5627143 : Perm (Fin 7) := mkPerm (![4,5,1,6,0,3,2]) (![4,2,6,5,0,1,3]) (by decide) (by decide)

private def p5627314 : Perm (Fin 7) := mkPerm (![4,5,1,6,2,0,3]) (![5,2,4,6,0,1,3]) (by decide) (by decide)

private def p5631274 : Perm (Fin 7) := mkPerm (![4,5,2,0,1,6,3]) (![3,4,2,6,0,1,5]) (by decide) (by decide)

private def p5631427 : Perm (Fin 7) := mkPerm (![4,5,2,0,3,1,6]) (![3,5,2,4,0,1,6]) (by decide) (by decide)

private def p5631472 : Perm (Fin 7) := mkPerm (![4,5,2,0,3,6,1]) (![3,6,2,4,0,1,5]) (by decide) (by decide)

private def p5631724 : Perm (Fin 7) := mkPerm (![4,5,2,0,6,1,3]) (![3,5,2,6,0,1,4]) (by decide) (by decide)

private def p5634127 : Perm (Fin 7) := mkPerm (![4,5,2,3,0,1,6]) (![4,5,2,3,0,1,6]) (by decide) (by decide)

private def p5634172 : Perm (Fin 7) := mkPerm (![4,5,2,3,0,6,1]) (![4,6,2,3,0,1,5]) (by decide) (by decide)

private def p5634712 : Perm (Fin 7) := mkPerm (![4,5,2,3,6,0,1]) (![5,6,2,3,0,1,4]) (by decide) (by decide)

private def p5637124 : Perm (Fin 7) := mkPerm (![4,5,2,6,0,1,3]) (![4,5,2,6,0,1,3]) (by decide) (by decide)

private def p5637142 : Perm (Fin 7) := mkPerm (![4,5,2,6,0,3,1]) (![4,6,2,5,0,1,3]) (by decide) (by decide)

private def p5637412 : Perm (Fin 7) := mkPerm (![4,5,2,6,3,0,1]) (![5,6,2,4,0,1,3]) (by decide) (by decide)

private def p5641273 : Perm (Fin 7) := mkPerm (![4,5,3,0,1,6,2]) (![3,4,6,2,0,1,5]) (by decide) (by decide)

private def p5641723 : Perm (Fin 7) := mkPerm (![4,5,3,0,6,1,2]) (![3,5,6,2,0,1,4]) (by decide) (by decide)

private def p5647123 : Perm (Fin 7) := mkPerm (![4,5,3,6,0,1,2]) (![4,5,6,2,0,1,3]) (by decide) (by decide)

private def p5671243 : Perm (Fin 7) := mkPerm (![4,5,6,0,1,3,2]) (![3,4,6,5,0,1,2]) (by decide) (by decide)

private def p5671324 : Perm (Fin 7) := mkPerm (![4,5,6,0,2,1,3]) (![3,5,4,6,0,1,2]) (by decide) (by decide)

private def p5671342 : Perm (Fin 7) := mkPerm (![4,5,6,0,2,3,1]) (![3,6,4,5,0,1,2]) (by decide) (by decide)

private def p5671423 : Perm (Fin 7) := mkPerm (![4,5,6,0,3,1,2]) (![3,5,6,4,0,1,2]) (by decide) (by decide)

private def p5672134 : Perm (Fin 7) := mkPerm (![4,5,6,1,0,2,3]) (![4,3,5,6,0,1,2]) (by decide) (by decide)

private def p5672143 : Perm (Fin 7) := mkPerm (![4,5,6,1,0,3,2]) (![4,3,6,5,0,1,2]) (by decide) (by decide)

private def p5672314 : Perm (Fin 7) := mkPerm (![4,5,6,1,2,0,3]) (![5,3,4,6,0,1,2]) (by decide) (by decide)

private def p5672341 : Perm (Fin 7) := mkPerm (![4,5,6,1,2,3,0]) (![6,3,4,5,0,1,2]) (by decide) (by decide)

private def p5672413 : Perm (Fin 7) := mkPerm (![4,5,6,1,3,0,2]) (![5,3,6,4,0,1,2]) (by decide) (by decide)

private def p5673124 : Perm (Fin 7) := mkPerm (![4,5,6,2,0,1,3]) (![4,5,3,6,0,1,2]) (by decide) (by decide)

private def p5673142 : Perm (Fin 7) := mkPerm (![4,5,6,2,0,3,1]) (![4,6,3,5,0,1,2]) (by decide) (by decide)

private def p5673412 : Perm (Fin 7) := mkPerm (![4,5,6,2,3,0,1]) (![5,6,3,4,0,1,2]) (by decide) (by decide)

private def p5674123 : Perm (Fin 7) := mkPerm (![4,5,6,3,0,1,2]) (![4,5,6,3,0,1,2]) (by decide) (by decide)

private def p5713264 : Perm (Fin 7) := mkPerm (![4,6,0,2,1,5,3]) (![2,4,3,6,0,5,1]) (by decide) (by decide)

private def p5714623 : Perm (Fin 7) := mkPerm (![4,6,0,3,5,1,2]) (![2,5,6,3,0,4,1]) (by decide) (by decide)

private def p5721364 : Perm (Fin 7) := mkPerm (![4,6,1,0,2,5,3]) (![3,2,4,6,0,5,1]) (by decide) (by decide)

private def p5721436 : Perm (Fin 7) := mkPerm (![4,6,1,0,3,2,5]) (![3,2,5,4,0,6,1]) (by decide) (by decide)

private def p5721463 : Perm (Fin 7) := mkPerm (![4,6,1,0,3,5,2]) (![3,2,6,4,0,5,1]) (by decide) (by decide)

private def p5721634 : Perm (Fin 7) := mkPerm (![4,6,1,0,5,2,3]) (![3,2,5,6,0,4,1]) (by decide) (by decide)

private def p5723614 : Perm (Fin 7) := mkPerm (![4,6,1,2,5,0,3]) (![5,2,3,6,0,4,1]) (by decide) (by decide)

private def p5724136 : Perm (Fin 7) := mkPerm (![4,6,1,3,0,2,5]) (![4,2,5,3,0,6,1]) (by decide) (by decide)

private def p5724613 : Perm (Fin 7) := mkPerm (![4,6,1,3,5,0,2]) (![5,2,6,3,0,4,1]) (by decide) (by decide)

private def p5726134 : Perm (Fin 7) := mkPerm (![4,6,1,5,0,2,3]) (![4,2,5,6,0,3,1]) (by decide) (by decide)

private def p5731426 : Perm (Fin 7) := mkPerm (![4,6,2,0,3,1,5]) (![3,5,2,4,0,6,1]) (by decide) (by decide)

private def p5731462 : Perm (Fin 7) := mkPerm (![4,6,2,0,3,5,1]) (![3,6,2,4,0,5,1]) (by decide) (by decide)

private def p5731624 : Perm (Fin 7) := mkPerm (![4,6,2,0,5,1,3]) (![3,5,2,6,0,4,1]) (by decide) (by decide)

private def p5734126 : Perm (Fin 7) := mkPerm (![4,6,2,3,0,1,5]) (![4,5,2,3,0,6,1]) (by decide) (by decide)

private def p5734612 : Perm (Fin 7) := mkPerm (![4,6,2,3,5,0,1]) (![5,6,2,3,0,4,1]) (by decide) (by decide)

private def p5736124 : Perm (Fin 7) := mkPerm (![4,6,2,5,0,1,3]) (![4,5,2,6,0,3,1]) (by decide) (by decide)

private def p5746123 : Perm (Fin 7) := mkPerm (![4,6,3,5,0,1,2]) (![4,5,6,2,0,3,1]) (by decide) (by decide)

private def p6132754 : Perm (Fin 7) := mkPerm (![5,0,2,1,6,4,3]) (![1,3,2,6,5,0,4]) (by decide) (by decide)

private def p6142753 : Perm (Fin 7) := mkPerm (![5,0,3,1,6,4,2]) (![1,3,6,2,5,0,4]) (by decide) (by decide)

private def p6147523 : Perm (Fin 7) := mkPerm (![5,0,3,6,4,1,2]) (![1,5,6,2,4,0,3]) (by decide) (by decide)

private def p6173254 : Perm (Fin 7) := mkPerm (![5,0,6,2,1,4,3]) (![1,4,3,6,5,0,2]) (by decide) (by decide)

private def p6173524 : Perm (Fin 7) := mkPerm (![5,0,6,2,4,1,3]) (![1,5,3,6,4,0,2]) (by decide) (by decide)

private def p6174253 : Perm (Fin 7) := mkPerm (![5,0,6,3,1,4,2]) (![1,4,6,3,5,0,2]) (by decide) (by decide)

private def p6174523 : Perm (Fin 7) := mkPerm (![5,0,6,3,4,1,2]) (![1,5,6,3,4,0,2]) (by decide) (by decide)

private def p6213754 : Perm (Fin 7) := mkPerm (![5,1,0,2,6,4,3]) (![2,1,3,6,5,0,4]) (by decide) (by decide)

private def p6214375 : Perm (Fin 7) := mkPerm (![5,1,0,3,2,6,4]) (![2,1,4,3,6,0,5]) (by decide) (by decide)

private def p6214753 : Perm (Fin 7) := mkPerm (![5,1,0,3,6,4,2]) (![2,1,6,3,5,0,4]) (by decide) (by decide)

private def p6215374 : Perm (Fin 7) := mkPerm (![5,1,0,4,2,6,3]) (![2,1,4,6,3,0,5]) (by decide) (by decide)

private def p6215734 : Perm (Fin 7) := mkPerm (![5,1,0,4,6,2,3]) (![2,1,5,6,3,0,4]) (by decide) (by decide)

private def p6217354 : Perm (Fin 7) := mkPerm (![5,1,0,6,2,4,3]) (![2,1,4,6,5,0,3]) (by decide) (by decide)

private def p6217435 : Perm (Fin 7) := mkPerm (![5,1,0,6,3,2,4]) (![2,1,5,4,6,0,3]) (by decide) (by decide)

private def p6237154 : Perm (Fin 7) := mkPerm (![5,1,2,6,0,4,3]) (![4,1,2,6,5,0,3]) (by decide) (by decide)

private def p6241375 : Perm (Fin 7) := mkPerm (![5,1,3,0,2,6,4]) (![3,1,4,2,6,0,5]) (by decide) (by decide)

private def p6247153 : Perm (Fin 7) := mkPerm (![5,1,3,6,0,4,2]) (![4,1,6,2,5,0,3]) (by decide) (by decide)

private def p6247513 : Perm (Fin 7) := mkPerm (![5,1,3,6,4,0,2]) (![5,1,6,2,4,0,3]) (by decide) (by decide)

private def p6257134 : Perm (Fin 7) := mkPerm (![5,1,4,6,0,2,3]) (![4,1,5,6,2,0,3]) (by decide) (by decide)

private def p6271354 : Perm (Fin 7) := mkPerm (![5,1,6,0,2,4,3]) (![3,1,4,6,5,0,2]) (by decide) (by decide)

private def p6271435 : Perm (Fin 7) := mkPerm (![5,1,6,0,3,2,4]) (![3,1,5,4,6,0,2]) (by decide) (by decide)

private def p6273154 : Perm (Fin 7) := mkPerm (![5,1,6,2,0,4,3]) (![4,1,3,6,5,0,2]) (by decide) (by decide)

private def p6273514 : Perm (Fin 7) := mkPerm (![5,1,6,2,4,0,3]) (![5,1,3,6,4,0,2]) (by decide) (by decide)

private def p6314275 : Perm (Fin 7) := mkPerm (![5,2,0,3,1,6,4]) (![2,4,1,3,6,0,5]) (by decide) (by decide)

private def p6317254 : Perm (Fin 7) := mkPerm (![5,2,0,6,1,4,3]) (![2,4,1,6,5,0,3]) (by decide) (by decide)

private def p6341275 : Perm (Fin 7) := mkPerm (![5,2,3,0,1,6,4]) (![3,4,1,2,6,0,5]) (by decide) (by decide)

private def p6341725 : Perm (Fin 7) := mkPerm (![5,2,3,0,6,1,4]) (![3,5,1,2,6,0,4]) (by decide) (by decide)

private def p6347152 : Perm (Fin 7) := mkPerm (![5,2,3,6,0,4,1]) (![4,6,1,2,5,0,3]) (by decide) (by decide)

private def p6347512 : Perm (Fin 7) := mkPerm (![5,2,3,6,4,0,1]) (![5,6,1,2,4,0,3]) (by decide) (by decide)

private def p6357124 : Perm (Fin 7) := mkPerm (![5,2,4,6,0,1,3]) (![4,5,1,6,2,0,3]) (by decide) (by decide)

private def p6371254 : Perm (Fin 7) := mkPerm (![5,2,6,0,1,4,3]) (![3,4,1,6,5,0,2]) (by decide) (by decide)

private def p6371452 : Perm (Fin 7) := mkPerm (![5,2,6,0,3,4,1]) (![3,6,1,4,5,0,2]) (by decide) (by decide)

private def p6371524 : Perm (Fin 7) := mkPerm (![5,2,6,0,4,1,3]) (![3,5,1,6,4,0,2]) (by decide) (by decide)

private def p6374125 : Perm (Fin 7) := mkPerm (![5,2,6,3,0,1,4]) (![4,5,1,3,6,0,2]) (by decide) (by decide)

private def p6374152 : Perm (Fin 7) := mkPerm (![5,2,6,3,0,4,1]) (![4,6,1,3,5,0,2]) (by decide) (by decide)

private def p6374512 : Perm (Fin 7) := mkPerm (![5,2,6,3,4,0,1]) (![5,6,1,3,4,0,2]) (by decide) (by decide)

private def p6415273 : Perm (Fin 7) := mkPerm (![5,3,0,4,1,6,2]) (![2,4,6,1,3,0,5]) (by decide) (by decide)

private def p6415723 : Perm (Fin 7) := mkPerm (![5,3,0,4,6,1,2]) (![2,5,6,1,3,0,4]) (by decide) (by decide)

private def p6417253 : Perm (Fin 7) := mkPerm (![5,3,0,6,1,4,2]) (![2,4,6,1,5,0,3]) (by decide) (by decide)

private def p6451273 : Perm (Fin 7) := mkPerm (![5,3,4,0,1,6,2]) (![3,4,6,1,2,0,5]) (by decide) (by decide)

private def p6451723 : Perm (Fin 7) := mkPerm (![5,3,4,0,6,1,2]) (![3,5,6,1,2,0,4]) (by decide) (by decide)

private def p6457123 : Perm (Fin 7) := mkPerm (![5,3,4,6,0,1,2]) (![4,5,6,1,2,0,3]) (by decide) (by decide)

private def p6471253 : Perm (Fin 7) := mkPerm (![5,3,6,0,1,4,2]) (![3,4,6,1,5,0,2]) (by decide) (by decide)

private def p6471523 : Perm (Fin 7) := mkPerm (![5,3,6,0,4,1,2]) (![3,5,6,1,4,0,2]) (by decide) (by decide)

private def p6475123 : Perm (Fin 7) := mkPerm (![5,3,6,4,0,1,2]) (![4,5,6,1,3,0,2]) (by decide) (by decide)

private def p6713254 : Perm (Fin 7) := mkPerm (![5,6,0,2,1,4,3]) (![2,4,3,6,5,0,1]) (by decide) (by decide)

private def p6713524 : Perm (Fin 7) := mkPerm (![5,6,0,2,4,1,3]) (![2,5,3,6,4,0,1]) (by decide) (by decide)

private def p6714253 : Perm (Fin 7) := mkPerm (![5,6,0,3,1,4,2]) (![2,4,6,3,5,0,1]) (by decide) (by decide)

private def p6714523 : Perm (Fin 7) := mkPerm (![5,6,0,3,4,1,2]) (![2,5,6,3,4,0,1]) (by decide) (by decide)

private def p6721354 : Perm (Fin 7) := mkPerm (![5,6,1,0,2,4,3]) (![3,2,4,6,5,0,1]) (by decide) (by decide)

private def p6721435 : Perm (Fin 7) := mkPerm (![5,6,1,0,3,2,4]) (![3,2,5,4,6,0,1]) (by decide) (by decide)

private def p6721453 : Perm (Fin 7) := mkPerm (![5,6,1,0,3,4,2]) (![3,2,6,4,5,0,1]) (by decide) (by decide)

private def p6721534 : Perm (Fin 7) := mkPerm (![5,6,1,0,4,2,3]) (![3,2,5,6,4,0,1]) (by decide) (by decide)

private def p6723154 : Perm (Fin 7) := mkPerm (![5,6,1,2,0,4,3]) (![4,2,3,6,5,0,1]) (by decide) (by decide)

private def p6723514 : Perm (Fin 7) := mkPerm (![5,6,1,2,4,0,3]) (![5,2,3,6,4,0,1]) (by decide) (by decide)

private def p6724135 : Perm (Fin 7) := mkPerm (![5,6,1,3,0,2,4]) (![4,2,5,3,6,0,1]) (by decide) (by decide)

private def p6724153 : Perm (Fin 7) := mkPerm (![5,6,1,3,0,4,2]) (![4,2,6,3,5,0,1]) (by decide) (by decide)

private def p6724513 : Perm (Fin 7) := mkPerm (![5,6,1,3,4,0,2]) (![5,2,6,3,4,0,1]) (by decide) (by decide)

private def p6725134 : Perm (Fin 7) := mkPerm (![5,6,1,4,0,2,3]) (![4,2,5,6,3,0,1]) (by decide) (by decide)

private def p6731254 : Perm (Fin 7) := mkPerm (![5,6,2,0,1,4,3]) (![3,4,2,6,5,0,1]) (by decide) (by decide)

private def p6731425 : Perm (Fin 7) := mkPerm (![5,6,2,0,3,1,4]) (![3,5,2,4,6,0,1]) (by decide) (by decide)

private def p6731452 : Perm (Fin 7) := mkPerm (![5,6,2,0,3,4,1]) (![3,6,2,4,5,0,1]) (by decide) (by decide)

private def p6731524 : Perm (Fin 7) := mkPerm (![5,6,2,0,4,1,3]) (![3,5,2,6,4,0,1]) (by decide) (by decide)

private def p6734125 : Perm (Fin 7) := mkPerm (![5,6,2,3,0,1,4]) (![4,5,2,3,6,0,1]) (by decide) (by decide)

private def p6734152 : Perm (Fin 7) := mkPerm (![5,6,2,3,0,4,1]) (![4,6,2,3,5,0,1]) (by decide) (by decide)

private def p6734512 : Perm (Fin 7) := mkPerm (![5,6,2,3,4,0,1]) (![5,6,2,3,4,0,1]) (by decide) (by decide)

private def p6735124 : Perm (Fin 7) := mkPerm (![5,6,2,4,0,1,3]) (![4,5,2,6,3,0,1]) (by decide) (by decide)

private def p6741253 : Perm (Fin 7) := mkPerm (![5,6,3,0,1,4,2]) (![3,4,6,2,5,0,1]) (by decide) (by decide)

private def p6741523 : Perm (Fin 7) := mkPerm (![5,6,3,0,4,1,2]) (![3,5,6,2,4,0,1]) (by decide) (by decide)

private def p6745123 : Perm (Fin 7) := mkPerm (![5,6,3,4,0,1,2]) (![4,5,6,2,3,0,1]) (by decide) (by decide)

private def p7214365 : Perm (Fin 7) := mkPerm (![6,1,0,3,2,5,4]) (![2,1,4,3,6,5,0]) (by decide) (by decide)

private def p7214635 : Perm (Fin 7) := mkPerm (![6,1,0,3,5,2,4]) (![2,1,5,3,6,4,0]) (by decide) (by decide)

private def p7215364 : Perm (Fin 7) := mkPerm (![6,1,0,4,2,5,3]) (![2,1,4,6,3,5,0]) (by decide) (by decide)

private def p7215634 : Perm (Fin 7) := mkPerm (![6,1,0,4,5,2,3]) (![2,1,5,6,3,4,0]) (by decide) (by decide)

private def p7241365 : Perm (Fin 7) := mkPerm (![6,1,3,0,2,5,4]) (![3,1,4,2,6,5,0]) (by decide) (by decide)

private def p7246135 : Perm (Fin 7) := mkPerm (![6,1,3,5,0,2,4]) (![4,1,5,2,6,3,0]) (by decide) (by decide)

private def p7251634 : Perm (Fin 7) := mkPerm (![6,1,4,0,5,2,3]) (![3,1,5,6,2,4,0]) (by decide) (by decide)

private def p7256134 : Perm (Fin 7) := mkPerm (![6,1,4,5,0,2,3]) (![4,1,5,6,2,3,0]) (by decide) (by decide)

private def p7314265 : Perm (Fin 7) := mkPerm (![6,2,0,3,1,5,4]) (![2,4,1,3,6,5,0]) (by decide) (by decide)

private def p7315624 : Perm (Fin 7) := mkPerm (![6,2,0,4,5,1,3]) (![2,5,1,6,3,4,0]) (by decide) (by decide)

private def p7341265 : Perm (Fin 7) := mkPerm (![6,2,3,0,1,5,4]) (![3,4,1,2,6,5,0]) (by decide) (by decide)

private def p7341625 : Perm (Fin 7) := mkPerm (![6,2,3,0,5,1,4]) (![3,5,1,2,6,4,0]) (by decide) (by decide)

private def p7346125 : Perm (Fin 7) := mkPerm (![6,2,3,5,0,1,4]) (![4,5,1,2,6,3,0]) (by decide) (by decide)

private def p7351264 : Perm (Fin 7) := mkPerm (![6,2,4,0,1,5,3]) (![3,4,1,6,2,5,0]) (by decide) (by decide)

private def p7415263 : Perm (Fin 7) := mkPerm (![6,3,0,4,1,5,2]) (![2,4,6,1,3,5,0]) (by decide) (by decide)

private def p7415623 : Perm (Fin 7) := mkPerm (![6,3,0,4,5,1,2]) (![2,5,6,1,3,4,0]) (by decide) (by decide)

private def p7451263 : Perm (Fin 7) := mkPerm (![6,3,4,0,1,5,2]) (![3,4,6,1,2,5,0]) (by decide) (by decide)

private def p7456123 : Perm (Fin 7) := mkPerm (![6,3,4,5,0,1,2]) (![4,5,6,1,2,3,0]) (by decide) (by decide)

private def table : List {p : Perm (Fin 7) // Reached p} := [
⟨p1432765,rename (Reached.transpose (rp1432765)) (by decide)⟩,
⟨p1437625,rename (rp1437625) (by decide)⟩,
⟨p1473265,rename (rp1473265) (by decide)⟩,
⟨p1473625,rename (rp1473625) (by decide)⟩,
⟨p1537624,rename (rp1537624) (by decide)⟩,
⟨p1542763,rename (Reached.transpose (rp1473265)) (by decide)⟩,
⟨p1547263,rename (rp1547263) (by decide)⟩,
⟨p1547623,rename (rp1547623) (by decide)⟩,
⟨p1573264,rename (Reached.transpose (rp1547263)) (by decide)⟩,
⟨p1574623,rename (rp1574623) (by decide)⟩,
⟨p1632754,rename (Reached.transpose (rp1437625)) (by decide)⟩,
⟨p1637254,rename (Reached.transpose (rp1537624)) (by decide)⟩,
⟨p1642753,rename (Reached.transpose (rp1473625)) (by decide)⟩,
⟨p1647523,rename (rp1647523) (by decide)⟩,
⟨p1673254,rename (Reached.transpose (rp1547623)) (by decide)⟩,
⟨p1673524,rename (Reached.transpose (rp1647523)) (by decide)⟩,
⟨p1674253,rename (Reached.transpose (rp1574623)) (by decide)⟩,
⟨p1674523,rename (Reached.transpose (rp1674523)) (by decide)⟩,
⟨p2143765,rename (Reached.transpose (rp2143765)) (by decide)⟩,
⟨p2147365,rename (rp2147365) (by decide)⟩,
⟨p2147635,rename (rp2147635) (by decide)⟩,
⟨p2153764,rename (Reached.transpose (rp2147365)) (by decide)⟩,
⟨p2154376,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2154376))))) (by decide)⟩,
⟨p2154736,rename (rp2154736) (by decide)⟩,
⟨p2154763,rename (rp2154763) (by decide)⟩,
⟨p2157364,rename (Reached.transpose (rp2157364)) (by decide)⟩,
⟨p2157436,rename (rp2157436) (by decide)⟩,
⟨p2157463,rename (rp2157463) (by decide)⟩,
⟨p2157634,rename (rp2157634) (by decide)⟩,
⟨p2163754,rename (Reached.transpose (rp2147635)) (by decide)⟩,
⟨p2164375,rename (Reached.transpose (rp2154736)) (by decide)⟩,
⟨p2164735,rename (Reached.transpose (rp2164735)) (by decide)⟩,
⟨p2164753,rename (rp2164753) (by decide)⟩,
⟨p2165374,rename (Reached.transpose (rp2157436)) (by decide)⟩,
⟨p2165734,rename (rp2165734) (by decide)⟩,
⟨p2167354,rename (Reached.transpose (rp2157634)) (by decide)⟩,
⟨p2167435,rename (Reached.transpose (rp2165734)) (by decide)⟩,
⟨p2167453,rename (rp2167453) (by decide)⟩,
⟨p2167534,rename (Reached.transpose (rp2167534)) (by decide)⟩,
⟨p2174365,rename (Reached.transpose (rp2154763)) (by decide)⟩,
⟨p2174635,rename (Reached.transpose (rp2164753)) (by decide)⟩,
⟨p2175364,rename (Reached.transpose (rp2157463)) (by decide)⟩,
⟨p2175634,rename (Reached.transpose (rp2167453)) (by decide)⟩,
⟨p2413765,rename (rp2413765) (by decide)⟩,
⟨p2417365,rename (rp2417365) (by decide)⟩,
⟨p2417635,rename (rp2417635) (by decide)⟩,
⟨p2431765,rename (rp2431765) (by decide)⟩,
⟨p2437165,rename (rp2437165) (by decide)⟩,
⟨p2437615,rename (rp2437615) (by decide)⟩,
⟨p2471635,rename (rp2471635) (by decide)⟩,
⟨p2473165,rename (rp2473165) (by decide)⟩,
⟨p2473615,rename (rp2473615) (by decide)⟩,
⟨p2514376,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2154736))))) (by decide)⟩,
⟨p2514736,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2514736))))) (by decide)⟩,
⟨p2514763,rename (rp2514763) (by decide)⟩,
⟨p2517364,rename (rp2517364) (by decide)⟩,
⟨p2517436,rename (rp2517436) (by decide)⟩,
⟨p2517634,rename (rp2517634) (by decide)⟩,
⟨p2531764,rename (rp2531764) (by decide)⟩,
⟨p2541376,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2157436))))) (by decide)⟩,
⟨p2541736,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2517436))))) (by decide)⟩,
⟨p2541763,rename (rp2541763) (by decide)⟩,
⟨p2547163,rename (rp2547163) (by decide)⟩,
⟨p2547613,rename (rp2547613) (by decide)⟩,
⟨p2571634,rename (rp2571634) (by decide)⟩,
⟨p2574613,rename (rp2574613) (by decide)⟩,
⟨p2576134,rename (rp2576134) (by decide)⟩,
⟨p2615374,rename (rp2615374) (by decide)⟩,
⟨p2615734,rename (rp2615734) (by decide)⟩,
⟨p2617453,rename (rp2617453) (by decide)⟩,
⟨p2617534,rename (rp2617534) (by decide)⟩,
⟨p2631754,rename (rp2631754) (by decide)⟩,
⟨p2641375,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2615374)))) (by decide)⟩,
⟨p2641735,rename (rp2641735) (by decide)⟩,
⟨p2647513,rename (rp2647513) (by decide)⟩,
⟨p2651734,rename (rp2651734) (by decide)⟩,
⟨p2657134,rename (rp2657134) (by decide)⟩,
⟨p2671354,rename (rp2671354) (by decide)⟩,
⟨p2671435,rename (rp2671435) (by decide)⟩,
⟨p2671453,rename (rp2671453) (by decide)⟩,
⟨p2671534,rename (rp2671534) (by decide)⟩,
⟨p2673154,rename (rp2673154) (by decide)⟩,
⟨p2673514,rename (rp2673514) (by decide)⟩,
⟨p2674135,rename (rp2674135) (by decide)⟩,
⟨p2674513,rename (rp2674513) (by decide)⟩,
⟨p2675134,rename (rp2675134) (by decide)⟩,
⟨p2714365,rename (Reached.reflect (Reached.transpose (rp2674513))) (by decide)⟩,
⟨p2714635,rename (Reached.reflect (Reached.transpose (rp2574613))) (by decide)⟩,
⟨p2715364,rename (Reached.reflect (Reached.transpose (rp2647513))) (by decide)⟩,
⟨p2715634,rename (Reached.reflect (Reached.transpose (rp2547613))) (by decide)⟩,
⟨p2741365,rename (Reached.reflect (Reached.transpose (rp2673514))) (by decide)⟩,
⟨p2746135,rename (Reached.reflect (Reached.transpose (rp2473615))) (by decide)⟩,
⟨p2756134,rename (Reached.reflect (Reached.transpose (rp2437615))) (by decide)⟩,
⟨p3142765,rename (Reached.transpose (rp2413765)) (by decide)⟩,
⟨p3152764,rename (Reached.transpose (rp2417365)) (by decide)⟩,
⟨p3154276,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2154736)))) (by decide)⟩,
⟨p3154762,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2674513)))) (by decide)⟩,
⟨p3157264,rename (Reached.transpose (rp2517364)) (by decide)⟩,
⟨p3157426,rename (Reached.transpose (rp2615374)) (by decide)⟩,
⟨p3157462,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2647513)))) (by decide)⟩,
⟨p3162754,rename (Reached.transpose (rp2417635)) (by decide)⟩,
⟨p3164275,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2514736)))) (by decide)⟩,
⟨p3164752,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2574613)))) (by decide)⟩,
⟨p3165274,rename (Reached.transpose (rp2517436)) (by decide)⟩,
⟨p3167254,rename (Reached.transpose (rp2517634)) (by decide)⟩,
⟨p3167425,rename (Reached.transpose (rp2615734)) (by decide)⟩,
⟨p3167452,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2547613)))) (by decide)⟩,
⟨p3167524,rename (Reached.transpose (rp2617534)) (by decide)⟩,
⟨p3174265,rename (Reached.transpose (rp2514763)) (by decide)⟩,
⟨p3175624,rename (Reached.transpose (rp2617453)) (by decide)⟩,
⟨p3214765,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3214765))))) (by decide)⟩,
⟨p3215476,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2143765))))) (by decide)⟩,
⟨p3215746,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2413765))))) (by decide)⟩,
⟨p3215764,rename (rp3215764) (by decide)⟩,
⟨p3216475,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2413765)))) (by decide)⟩,
⟨p3216547,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp1432765))))) (by decide)⟩,
⟨p3216574,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2431765)))) (by decide)⟩,
⟨p3216745,rename (Reached.transpose (rp3216745)) (by decide)⟩,
⟨p3216754,rename (rp3216754) (by decide)⟩,
⟨p3217465,rename (Reached.transpose (rp3215764)) (by decide)⟩,
⟨p3217546,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2431765))))) (by decide)⟩,
⟨p3217564,rename (Reached.transpose (rp3217564)) (by decide)⟩,
⟨p3217645,rename (Reached.transpose (rp3216754)) (by decide)⟩,
⟨p3241765,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp3215764)))) (by decide)⟩,
⟨p3247165,rename (rp3247165) (by decide)⟩,
⟨p3247615,rename (Reached.transpose (Reached.reflect (rp2675134))) (by decide)⟩,
⟨p3251476,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2147365))))) (by decide)⟩,
⟨p3251746,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2417365))))) (by decide)⟩,
⟨p3251764,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp3251764)))) (by decide)⟩,
⟨p3254176,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2154763)))) (by decide)⟩,
⟨p3254716,rename (Reached.transpose (Reached.reflect (rp2674513))) (by decide)⟩,
⟨p3254761,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp1674523)))) (by decide)⟩,
⟨p3257164,rename (rp3257164) (by decide)⟩,
⟨p3257416,rename (Reached.transpose (Reached.reflect (rp2673514))) (by decide)⟩,
⟨p3257461,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp1647523)))) (by decide)⟩,
⟨p3257614,rename (Reached.transpose (Reached.reflect (rp2671534))) (by decide)⟩,
⟨p3261574,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2531764)))) (by decide)⟩,
⟨p3261745,rename (rp3261745) (by decide)⟩,
⟨p3261754,rename (rp3261754) (by decide)⟩,
⟨p3264175,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2514763)))) (by decide)⟩,
⟨p3264751,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp1574623)))) (by decide)⟩,
⟨p3265147,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp1473265))))) (by decide)⟩,
⟨p3265174,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2541763)))) (by decide)⟩,
⟨p3265714,rename (Reached.transpose (Reached.reflect (rp2671453))) (by decide)⟩,
⟨p3267415,rename (Reached.transpose (Reached.reflect (rp2673154))) (by decide)⟩,
⟨p3267451,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp1547623)))) (by decide)⟩,
⟨p3267514,rename (Reached.transpose (Reached.reflect (rp2671354))) (by decide)⟩,
⟨p3271465,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3247165))))) (by decide)⟩,
⟨p3271546,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2437165))))) (by decide)⟩,
⟨p3271564,rename (rp3271564) (by decide)⟩,
⟨p3271645,rename (rp3271645) (by decide)⟩,
⟨p3274165,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3274165))))) (by decide)⟩,
⟨p3274615,rename (Reached.transpose (Reached.reflect (rp2674135))) (by decide)⟩,
⟨p3275146,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2473165))))) (by decide)⟩,
⟨p3275614,rename (Reached.transpose (Reached.reflect (rp2671435))) (by decide)⟩,
⟨p3412765,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3216745))))) (by decide)⟩,
⟨p3417265,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3261745))))) (by decide)⟩,
⟨p3417625,rename (rp3417625) (by decide)⟩,
⟨p3421765,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp3216754)))) (by decide)⟩,
⟨p3427165,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3271645))))) (by decide)⟩,
⟨p3427615,rename (Reached.transpose (Reached.reflect (rp2576134))) (by decide)⟩,
⟨p3471625,rename (rp3471625) (by decide)⟩,
⟨p3512764,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp3261745)))) (by decide)⟩,
⟨p3514276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2164735))))) (by decide)⟩,
⟨p3517264,rename (Reached.transpose (rp3517264)) (by decide)⟩,
⟨p3517426,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2641735))))) (by decide)⟩,
⟨p3521476,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2147635))))) (by decide)⟩,
⟨p3521746,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2417635))))) (by decide)⟩,
⟨p3521764,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp3261754)))) (by decide)⟩,
⟨p3524176,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2164753)))) (by decide)⟩,
⟨p3524716,rename (Reached.transpose (Reached.reflect (rp2574613))) (by decide)⟩,
⟨p3524761,rename (Reached.transpose (Reached.reflect (rp1574623))) (by decide)⟩,
⟨p3527146,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2471635))))) (by decide)⟩,
⟨p3527614,rename (Reached.transpose (Reached.reflect (rp2571634))) (by decide)⟩,
⟨p3541276,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2165734)))) (by decide)⟩,
⟨p3541762,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2671453)))) (by decide)⟩,
⟨p3547126,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2671435))))) (by decide)⟩,
⟨p3547162,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2617453)))) (by decide)⟩,
⟨p3547612,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2167453)))) (by decide)⟩,
⟨p3571264,rename (rp3571264) (by decide)⟩,
⟨p3572164,rename (Reached.transpose (Reached.reflect (rp3471625))) (by decide)⟩,
⟨p3572416,rename (Reached.transpose (Reached.reflect (rp2473615))) (by decide)⟩,
⟨p3572461,rename (Reached.transpose (Reached.reflect (rp1473625))) (by decide)⟩,
⟨p3572614,rename (Reached.transpose (Reached.reflect (rp2471635))) (by decide)⟩,
⟨p3574126,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2674135))))) (by decide)⟩,
⟨p3574612,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2164753)))) (by decide)⟩,
⟨p3576124,rename (Reached.transpose (Reached.reflect (rp3271645))) (by decide)⟩,
⟨p3612754,rename (Reached.transpose (rp3417625)) (by decide)⟩,
⟨p3615274,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2641735)))) (by decide)⟩,
⟨p3617452,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2547163)))) (by decide)⟩,
⟨p3621547,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp1437625))))) (by decide)⟩,
⟨p3621574,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2631754)))) (by decide)⟩,
⟨p3621745,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3417625))))) (by decide)⟩,
⟨p3621754,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp3621754)))) (by decide)⟩,
⟨p3625147,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp1473625))))) (by decide)⟩,
⟨p3627145,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3471625))))) (by decide)⟩,
⟨p3627154,rename (Reached.transpose (Reached.reflect (rp3571264))) (by decide)⟩,
⟨p3627451,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp1547263)))) (by decide)⟩,
⟨p3641275,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2615734)))) (by decide)⟩,
⟨p3647512,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2157463)))) (by decide)⟩,
⟨p3651274,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2651734)))) (by decide)⟩,
⟨p3657124,rename (Reached.transpose (Reached.reflect (rp3271564))) (by decide)⟩,
⟨p3671452,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2541763)))) (by decide)⟩,
⟨p3671524,rename (Reached.reflect (Reached.transpose (rp3257164))) (by decide)⟩,
⟨p3672415,rename (Reached.transpose (Reached.reflect (rp2473165))) (by decide)⟩,
⟨p3672451,rename (Reached.transpose (Reached.reflect (rp1473265))) (by decide)⟩,
⟨p3674125,rename (Reached.reflect (Reached.transpose (rp3274165))) (by decide)⟩,
⟨p3674152,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2514763)))) (by decide)⟩,
⟨p3674512,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2154763)))) (by decide)⟩,
⟨p3675124,rename (Reached.reflect (Reached.transpose (rp3247165))) (by decide)⟩,
⟨p3715624,rename (Reached.reflect (Reached.transpose (rp2547163))) (by decide)⟩,
⟨p3721465,rename (Reached.reflect (Reached.transpose (rp2675134))) (by decide)⟩,
⟨p3721546,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2437615))))) (by decide)⟩,
⟨p3721564,rename (Reached.reflect (Reached.transpose (rp2657134))) (by decide)⟩,
⟨p3721645,rename (Reached.reflect (Reached.transpose (rp2576134))) (by decide)⟩,
⟨p3724165,rename (Reached.reflect (Reached.transpose (rp2674135))) (by decide)⟩,
⟨p3725146,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2473615))))) (by decide)⟩,
⟨p3741265,rename (Reached.reflect (Reached.transpose (rp2673154))) (by decide)⟩,
⟨p3746125,rename (Reached.reflect (Reached.transpose (rp2473165))) (by decide)⟩,
⟨p3756124,rename (Reached.reflect (Reached.transpose (rp2437165))) (by decide)⟩,
⟨p4132765,rename (Reached.transpose (rp2431765)) (by decide)⟩,
⟨p4137265,rename (Reached.transpose (rp2531764)) (by decide)⟩,
⟨p4137625,rename (Reached.transpose (rp2631754)) (by decide)⟩,
⟨p4153276,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2157436)))) (by decide)⟩,
⟨p4153726,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2615374))))) (by decide)⟩,
⟨p4153762,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2673514)))) (by decide)⟩,
⟨p4157623,rename (Reached.transpose (rp2671354)) (by decide)⟩,
⟨p4162753,rename (Reached.transpose (rp2471635)) (by decide)⟩,
⟨p4163275,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2517436)))) (by decide)⟩,
⟨p4163725,rename (Reached.transpose (rp2641735)) (by decide)⟩,
⟨p4165723,rename (Reached.transpose (rp2671435)) (by decide)⟩,
⟨p4167253,rename (Reached.transpose (rp2571634)) (by decide)⟩,
⟨p4167325,rename (Reached.transpose (rp2651734)) (by decide)⟩,
⟨p4167523,rename (Reached.transpose (rp2671534)) (by decide)⟩,
⟨p4173265,rename (Reached.transpose (rp2541763)) (by decide)⟩,
⟨p4175623,rename (Reached.transpose (rp2671453)) (by decide)⟩,
⟨p4213765,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3215764))))) (by decide)⟩,
⟨p4215376,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2147365)))) (by decide)⟩,
⟨p4215763,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp3247165)))) (by decide)⟩,
⟨p4216375,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2417365)))) (by decide)⟩,
⟨p4216573,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2437165)))) (by decide)⟩,
⟨p4216735,rename (Reached.transpose (rp3261745)) (by decide)⟩,
⟨p4216753,rename (Reached.transpose (rp3271645)) (by decide)⟩,
⟨p4217365,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3251764))))) (by decide)⟩,
⟨p4217536,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2531764))))) (by decide)⟩,
⟨p4217563,rename (Reached.transpose (rp3271564)) (by decide)⟩,
⟨p4217635,rename (Reached.transpose (rp3261754)) (by decide)⟩,
⟨p4231765,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3217564))))) (by decide)⟩,
⟨p4237165,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3271564))))) (by decide)⟩,
⟨p4237615,rename (Reached.transpose (Reached.reflect (rp2657134))) (by decide)⟩,
⟨p4251376,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2157364))))) (by decide)⟩,
⟨p4251736,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2517364))))) (by decide)⟩,
⟨p4251763,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp3257164)))) (by decide)⟩,
⟨p4253176,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2157463)))) (by decide)⟩,
⟨p4253716,rename (Reached.transpose (Reached.reflect (rp2647513))) (by decide)⟩,
⟨p4253761,rename (Reached.transpose (Reached.reflect (rp1647523))) (by decide)⟩,
⟨p4257613,rename (Reached.transpose (Reached.reflect (rp2617534))) (by decide)⟩,
⟨p4261375,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2517364)))) (by decide)⟩,
⟨p4261735,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3517264))))) (by decide)⟩,
⟨p4265137,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp1547263)))) (by decide)⟩,
⟨p4265173,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2547163)))) (by decide)⟩,
⟨p4265713,rename (Reached.transpose (Reached.reflect (rp2617453))) (by decide)⟩,
⟨p4267135,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3571264))))) (by decide)⟩,
⟨p4267351,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp1537624)))) (by decide)⟩,
⟨p4271365,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3257164))))) (by decide)⟩,
⟨p4276135,rename (Reached.reflect (Reached.transpose (rp3471625))) (by decide)⟩,
⟨p4312765,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3216754))))) (by decide)⟩,
⟨p4315276,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2147635)))) (by decide)⟩,
⟨p4315762,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2675134)))) (by decide)⟩,
⟨p4316275,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2417635)))) (by decide)⟩,
⟨p4316527,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp1437625)))) (by decide)⟩,
⟨p4316572,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2437615)))) (by decide)⟩,
⟨p4316725,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp3417625)))) (by decide)⟩,
⟨p4316752,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2576134)))) (by decide)⟩,
⟨p4317265,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3261754))))) (by decide)⟩,
⟨p4317526,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2631754))))) (by decide)⟩,
⟨p4317562,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2657134)))) (by decide)⟩,
⟨p4317625,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp3621754))))) (by decide)⟩,
⟨p4351276,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2157634)))) (by decide)⟩,
⟨p4351762,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2671534)))) (by decide)⟩,
⟨p4357126,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2671354))))) (by decide)⟩,
⟨p4357162,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2617534)))) (by decide)⟩,
⟨p4357612,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2167534)))) (by decide)⟩,
⟨p4361275,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2517634)))) (by decide)⟩,
⟨p4361527,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp1537624)))) (by decide)⟩,
⟨p4361752,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2571634)))) (by decide)⟩,
⟨p4365127,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp1547623)))) (by decide)⟩,
⟨p4365172,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2547613)))) (by decide)⟩,
⟨p4365712,rename (Reached.transpose (Reached.reflect (rp2167453))) (by decide)⟩,
⟨p4367152,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2517634)))) (by decide)⟩,
⟨p4367512,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2157634)))) (by decide)⟩,
⟨p4371562,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2651734)))) (by decide)⟩,
⟨p4371625,rename (Reached.reflect (Reached.transpose (rp3571264))) (by decide)⟩,
⟨p4375126,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2673154))))) (by decide)⟩,
⟨p4375162,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2615734)))) (by decide)⟩,
⟨p4375612,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2165734)))) (by decide)⟩,
⟨p4513276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2165734))))) (by decide)⟩,
⟨p4513726,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2615734))))) (by decide)⟩,
⟨p4513762,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2673154)))) (by decide)⟩,
⟨p4517263,rename (Reached.transpose (rp3571264)) (by decide)⟩,
⟨p4517326,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2651734))))) (by decide)⟩,
⟨p4521376,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2157634))))) (by decide)⟩,
⟨p4521736,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2517634))))) (by decide)⟩,
⟨p4523176,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2167453)))) (by decide)⟩,
⟨p4523716,rename (Reached.transpose (Reached.reflect (rp2547613))) (by decide)⟩,
⟨p4523761,rename (Reached.transpose (Reached.reflect (rp1547623))) (by decide)⟩,
⟨p4527136,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2571634))))) (by decide)⟩,
⟨p4527361,rename (Reached.transpose (Reached.reflect (rp1537624))) (by decide)⟩,
⟨p4527613,rename (Reached.transpose (Reached.reflect (rp2517634))) (by decide)⟩,
⟨p4531276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2167534))))) (by decide)⟩,
⟨p4531726,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2617534))))) (by decide)⟩,
⟨p4531762,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2671354)))) (by decide)⟩,
⟨p4537126,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2671534))))) (by decide)⟩,
⟨p4537612,rename (Reached.transpose (Reached.reflect (rp2157634))) (by decide)⟩,
⟨p4571263,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp3621754)))) (by decide)⟩,
⟨p4571326,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2657134))))) (by decide)⟩,
⟨p4571362,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2631754)))) (by decide)⟩,
⟨p4571623,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp3261754)))) (by decide)⟩,
⟨p4572136,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2576134))))) (by decide)⟩,
⟨p4572163,rename (Reached.transpose (Reached.reflect (rp3417625))) (by decide)⟩,
⟨p4572316,rename (Reached.transpose (Reached.reflect (rp2437615))) (by decide)⟩,
⟨p4572361,rename (Reached.transpose (Reached.reflect (rp1437625))) (by decide)⟩,
⟨p4572613,rename (Reached.transpose (Reached.reflect (rp2417635))) (by decide)⟩,
⟨p4573126,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2675134))))) (by decide)⟩,
⟨p4573612,rename (Reached.transpose (Reached.reflect (rp2147635))) (by decide)⟩,
⟨p4576123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp3216754)))) (by decide)⟩,
⟨p4612753,rename (Reached.transpose (rp3471625)) (by decide)⟩,
⟨p4617523,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp3257164)))) (by decide)⟩,
⟨p4621537,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp1537624))))) (by decide)⟩,
⟨p4621753,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp3571264)))) (by decide)⟩,
⟨p4623175,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2617453)))) (by decide)⟩,
⟨p4623715,rename (Reached.transpose (Reached.reflect (rp2547163))) (by decide)⟩,
⟨p4623751,rename (Reached.transpose (Reached.reflect (rp1547263))) (by decide)⟩,
⟨p4627153,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp3517264)))) (by decide)⟩,
⟨p4627513,rename (Reached.transpose (Reached.reflect (rp2517364))) (by decide)⟩,
⟨p4631275,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2617534)))) (by decide)⟩,
⟨p4635127,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp1647523)))) (by decide)⟩,
⟨p4635172,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2647513)))) (by decide)⟩,
⟨p4635712,rename (Reached.transpose (Reached.reflect (rp2157463))) (by decide)⟩,
⟨p4637125,rename (Reached.transpose (Reached.reflect (rp3257164))) (by decide)⟩,
⟨p4637152,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2517364)))) (by decide)⟩,
⟨p4637512,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2157364)))) (by decide)⟩,
⟨p4651273,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2657134)))) (by decide)⟩,
⟨p4651723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp3271564)))) (by decide)⟩,
⟨p4657123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp3217564)))) (by decide)⟩,
⟨p4671253,rename (Reached.reflect (Reached.transpose (rp3261754))) (by decide)⟩,
⟨p4671325,rename (Reached.reflect (Reached.transpose (rp3271564))) (by decide)⟩,
⟨p4671352,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2531764)))) (by decide)⟩,
⟨p4671523,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp3251764)))) (by decide)⟩,
⟨p4672135,rename (Reached.reflect (Reached.transpose (rp3271645))) (by decide)⟩,
⟨p4672153,rename (Reached.reflect (Reached.transpose (rp3261745))) (by decide)⟩,
⟨p4672315,rename (Reached.transpose (Reached.reflect (rp2437165))) (by decide)⟩,
⟨p4672513,rename (Reached.transpose (Reached.reflect (rp2417365))) (by decide)⟩,
⟨p4673125,rename (Reached.transpose (Reached.reflect (rp3247165))) (by decide)⟩,
⟨p4673512,rename (Reached.transpose (Reached.reflect (rp2147365))) (by decide)⟩,
⟨p4675123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp3215764)))) (by decide)⟩,
⟨p4713265,rename (Reached.reflect (Reached.transpose (rp2671453))) (by decide)⟩,
⟨p4715623,rename (Reached.reflect (Reached.transpose (rp2541763))) (by decide)⟩,
⟨p4721365,rename (Reached.reflect (Reached.transpose (rp2671534))) (by decide)⟩,
⟨p4721563,rename (Reached.reflect (Reached.transpose (rp2651734))) (by decide)⟩,
⟨p4721635,rename (Reached.reflect (Reached.transpose (rp2571634))) (by decide)⟩,
⟨p4723165,rename (Reached.reflect (Reached.transpose (rp2671435))) (by decide)⟩,
⟨p4725163,rename (Reached.reflect (Reached.transpose (rp2641735))) (by decide)⟩,
⟨p4725613,rename (Reached.transpose (Reached.reflect (rp2517436))) (by decide)⟩,
⟨p4726135,rename (Reached.reflect (Reached.transpose (rp2471635))) (by decide)⟩,
⟨p4731265,rename (Reached.reflect (Reached.transpose (rp2671354))) (by decide)⟩,
⟨p4735126,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2673514))))) (by decide)⟩,
⟨p4735162,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2615374)))) (by decide)⟩,
⟨p4735612,rename (Reached.transpose (Reached.reflect (rp2157436))) (by decide)⟩,
⟨p4751263,rename (Reached.reflect (Reached.transpose (rp2631754))) (by decide)⟩,
⟨p4751623,rename (Reached.reflect (Reached.transpose (rp2531764))) (by decide)⟩,
⟨p4756123,rename (Reached.reflect (Reached.transpose (rp2431765))) (by decide)⟩,
⟨p5132764,rename (Reached.transpose (rp2437165)) (by decide)⟩,
⟨p5142763,rename (Reached.transpose (rp2473165)) (by decide)⟩,
⟨p5147623,rename (Reached.transpose (rp2673154)) (by decide)⟩,
⟨p5163742,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2473615)))) (by decide)⟩,
⟨p5164723,rename (Reached.transpose (rp2674135)) (by decide)⟩,
⟨p5167243,rename (Reached.transpose (rp2576134)) (by decide)⟩,
⟨p5167324,rename (Reached.transpose (rp2657134)) (by decide)⟩,
⟨p5167342,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2437615)))) (by decide)⟩,
⟨p5167423,rename (Reached.transpose (rp2675134)) (by decide)⟩,
⟨p5173264,rename (Reached.transpose (rp2547163)) (by decide)⟩,
⟨p5213764,rename (Reached.transpose (rp3247165)) (by decide)⟩,
⟨p5214376,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2154763))))) (by decide)⟩,
⟨p5214736,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2514763))))) (by decide)⟩,
⟨p5214763,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp3274165)))) (by decide)⟩,
⟨p5216437,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp1473265)))) (by decide)⟩,
⟨p5216473,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2473165)))) (by decide)⟩,
⟨p5217364,rename (Reached.transpose (rp3257164)) (by decide)⟩,
⟨p5217436,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2541763))))) (by decide)⟩,
⟨p5231764,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp3271564)))) (by decide)⟩,
⟨p5237614,rename (Reached.transpose (Reached.reflect (rp2651734))) (by decide)⟩,
⟨p5241376,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2157463))))) (by decide)⟩,
⟨p5247613,rename (Reached.transpose (Reached.reflect (rp2615734))) (by decide)⟩,
⟨p5261437,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp1547263))))) (by decide)⟩,
⟨p5261734,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp3571264)))) (by decide)⟩,
⟨p5261743,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp3471625)))) (by decide)⟩,
⟨p5263741,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp1473625)))) (by decide)⟩,
⟨p5267134,rename (Reached.transpose (Reached.reflect (rp3621754))) (by decide)⟩,
⟨p5267143,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp3417625)))) (by decide)⟩,
⟨p5267314,rename (Reached.transpose (Reached.reflect (rp2631754))) (by decide)⟩,
⟨p5267341,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp1437625)))) (by decide)⟩,
⟨p5271436,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2547163))))) (by decide)⟩,
⟨p5273614,rename (Reached.transpose (Reached.reflect (rp2641735))) (by decide)⟩,
⟨p5276134,rename (Reached.reflect (Reached.transpose (rp3417625))) (by decide)⟩,
⟨p5312764,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp3271645)))) (by decide)⟩,
⟨p5314276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2164753))))) (by decide)⟩,
⟨p5314762,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2674135)))) (by decide)⟩,
⟨p5316274,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2471635)))) (by decide)⟩,
⟨p5316427,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp1473625)))) (by decide)⟩,
⟨p5316472,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2473615)))) (by decide)⟩,
⟨p5316724,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp3471625)))) (by decide)⟩,
⟨p5317624,rename (Reached.reflect (rp3571264)) (by decide)⟩,
⟨p5341276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2167453))))) (by decide)⟩,
⟨p5341726,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2617453))))) (by decide)⟩,
⟨p5341762,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2671435)))) (by decide)⟩,
⟨p5347126,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2671453))))) (by decide)⟩,
⟨p5347612,rename (Reached.transpose (Reached.reflect (rp2165734))) (by decide)⟩,
⟨p5361274,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2571634)))) (by decide)⟩,
⟨p5361742,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2471635)))) (by decide)⟩,
⟨p5364127,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp1574623)))) (by decide)⟩,
⟨p5364172,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2574613)))) (by decide)⟩,
⟨p5364712,rename (Reached.transpose (Reached.reflect (rp2164753))) (by decide)⟩,
⟨p5367124,rename (Reached.transpose (Reached.reflect (rp3261754))) (by decide)⟩,
⟨p5367142,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2417635)))) (by decide)⟩,
⟨p5367412,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2147635)))) (by decide)⟩,
⟨p5371462,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2641735)))) (by decide)⟩,
⟨p5371624,rename (Reached.reflect (Reached.transpose (rp3517264))) (by decide)⟩,
⟨p5374612,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2164735)))) (by decide)⟩,
⟨p5376124,rename (Reached.transpose (Reached.reflect (rp3261745))) (by decide)⟩,
⟨p5417263,rename (Reached.reflect (rp3471625)) (by decide)⟩,
⟨p5461273,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2576134)))) (by decide)⟩,
⟨p5461723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp3271645)))) (by decide)⟩,
⟨p5467123,rename (Reached.transpose (Reached.reflect (rp3216754))) (by decide)⟩,
⟨p5471263,rename (Reached.reflect (rp3417625)) (by decide)⟩,
⟨p5471623,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp3261745)))) (by decide)⟩,
⟨p5476123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp3216745)))) (by decide)⟩,
⟨p5613274,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2671435)))) (by decide)⟩,
⟨p5613742,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2473165)))) (by decide)⟩,
⟨p5614273,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2674135)))) (by decide)⟩,
⟨p5614723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp3274165)))) (by decide)⟩,
⟨p5617243,rename (Reached.reflect (rp3271645)) (by decide)⟩,
⟨p5617324,rename (Reached.reflect (rp3271564)) (by decide)⟩,
⟨p5617342,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2437165)))) (by decide)⟩,
⟨p5617423,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp3247165)))) (by decide)⟩,
⟨p5621374,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2671354)))) (by decide)⟩,
⟨p5621437,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp1547623))))) (by decide)⟩,
⟨p5621473,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2673154)))) (by decide)⟩,
⟨p5623174,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2671453)))) (by decide)⟩,
⟨p5623714,rename (Reached.transpose (Reached.reflect (rp2541763))) (by decide)⟩,
⟨p5623741,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp1473265)))) (by decide)⟩,
⟨p5624137,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp1574623))))) (by decide)⟩,
⟨p5624713,rename (Reached.transpose (Reached.reflect (rp2514763))) (by decide)⟩,
⟨p5627134,rename (Reached.reflect (rp3261754)) (by decide)⟩,
⟨p5627143,rename (Reached.reflect (rp3261745)) (by decide)⟩,
⟨p5627314,rename (Reached.transpose (Reached.reflect (rp2531764))) (by decide)⟩,
⟨p5631274,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2671534)))) (by decide)⟩,
⟨p5631427,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp1647523))))) (by decide)⟩,
⟨p5631472,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2673514)))) (by decide)⟩,
⟨p5631724,rename (Reached.reflect (rp3257164)) (by decide)⟩,
⟨p5634127,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp1674523))))) (by decide)⟩,
⟨p5634172,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2674513)))) (by decide)⟩,
⟨p5634712,rename (Reached.transpose (Reached.reflect (rp2154763))) (by decide)⟩,
⟨p5637124,rename (Reached.transpose (Reached.reflect (rp3251764))) (by decide)⟩,
⟨p5637142,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2417365)))) (by decide)⟩,
⟨p5637412,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2147365)))) (by decide)⟩,
⟨p5641273,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp2675134)))) (by decide)⟩,
⟨p5641723,rename (Reached.reflect (rp3247165)) (by decide)⟩,
⟨p5647123,rename (Reached.transpose (Reached.reflect (rp3215764))) (by decide)⟩,
⟨p5671243,rename (Reached.reflect (Reached.transpose (rp3216754))) (by decide)⟩,
⟨p5671324,rename (Reached.reflect (Reached.transpose (rp3217564))) (by decide)⟩,
⟨p5671342,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2431765)))) (by decide)⟩,
⟨p5671423,rename (Reached.reflect (Reached.transpose (rp3215764))) (by decide)⟩,
⟨p5672134,rename (Reached.reflect (rp3216754)) (by decide)⟩,
⟨p5672143,rename (Reached.reflect (Reached.transpose (rp3216745))) (by decide)⟩,
⟨p5672314,rename (Reached.transpose (Reached.reflect (rp2431765))) (by decide)⟩,
⟨p5672341,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp1432765)))) (by decide)⟩,
⟨p5672413,rename (Reached.transpose (Reached.reflect (rp2413765))) (by decide)⟩,
⟨p5673124,rename (Reached.reflect (rp3215764)) (by decide)⟩,
⟨p5673142,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2413765)))) (by decide)⟩,
⟨p5673412,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2143765)))) (by decide)⟩,
⟨p5674123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp3214765)))) (by decide)⟩,
⟨p5713264,rename (Reached.reflect (Reached.transpose (rp2617453))) (by decide)⟩,
⟨p5714623,rename (Reached.reflect (Reached.transpose (rp2514763))) (by decide)⟩,
⟨p5721364,rename (Reached.reflect (Reached.transpose (rp2617534))) (by decide)⟩,
⟨p5721436,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2547613))))) (by decide)⟩,
⟨p5721463,rename (Reached.reflect (Reached.transpose (rp2615734))) (by decide)⟩,
⟨p5721634,rename (Reached.reflect (Reached.transpose (rp2517634))) (by decide)⟩,
⟨p5723614,rename (Reached.reflect (Reached.transpose (rp2517436))) (by decide)⟩,
⟨p5724136,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2574613))))) (by decide)⟩,
⟨p5724613,rename (Reached.reflect (Reached.transpose (rp2514736))) (by decide)⟩,
⟨p5726134,rename (Reached.reflect (Reached.transpose (rp2417635))) (by decide)⟩,
⟨p5731426,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2647513))))) (by decide)⟩,
⟨p5731462,rename (Reached.reflect (Reached.transpose (rp2615374))) (by decide)⟩,
⟨p5731624,rename (Reached.reflect (Reached.transpose (rp2517364))) (by decide)⟩,
⟨p5734126,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp2674513))))) (by decide)⟩,
⟨p5734612,rename (Reached.transpose (Reached.reflect (rp2154736))) (by decide)⟩,
⟨p5736124,rename (Reached.reflect (Reached.transpose (rp2417365))) (by decide)⟩,
⟨p5746123,rename (Reached.reflect (Reached.transpose (rp2413765))) (by decide)⟩,
⟨p6132754,rename (Reached.transpose (rp2437615)) (by decide)⟩,
⟨p6142753,rename (Reached.transpose (rp2473615)) (by decide)⟩,
⟨p6147523,rename (Reached.transpose (rp2673514)) (by decide)⟩,
⟨p6173254,rename (Reached.transpose (rp2547613)) (by decide)⟩,
⟨p6173524,rename (Reached.transpose (rp2647513)) (by decide)⟩,
⟨p6174253,rename (Reached.transpose (rp2574613)) (by decide)⟩,
⟨p6174523,rename (Reached.transpose (rp2674513)) (by decide)⟩,
⟨p6213754,rename (Reached.reflect (rp2675134)) (by decide)⟩,
⟨p6214375,rename (Reached.reflect (rp2674513)) (by decide)⟩,
⟨p6214753,rename (Reached.reflect (rp2674135)) (by decide)⟩,
⟨p6215374,rename (Reached.reflect (rp2673514)) (by decide)⟩,
⟨p6215734,rename (Reached.reflect (rp2673154)) (by decide)⟩,
⟨p6217354,rename (Reached.reflect (rp2671534)) (by decide)⟩,
⟨p6217435,rename (Reached.reflect (rp2671453)) (by decide)⟩,
⟨p6217453,rename (Reached.reflect (rp2671435)) (by decide)⟩,
⟨p6217534,rename (Reached.reflect (rp2671354)) (by decide)⟩,
⟨p6231754,rename (Reached.reflect (rp2657134)) (by decide)⟩,
⟨p6237154,rename (Reached.reflect (rp2651734)) (by decide)⟩,
⟨p6241375,rename (Reached.reflect (rp2647513)) (by decide)⟩,
⟨p6247153,rename (Reached.reflect (rp2641735)) (by decide)⟩,
⟨p6247513,rename (Reached.transpose (Reached.reflect (rp2615374))) (by decide)⟩,
⟨p6257134,rename (Reached.reflect (rp2631754)) (by decide)⟩,
⟨p6271354,rename (Reached.reflect (rp2617534)) (by decide)⟩,
⟨p6271435,rename (Reached.reflect (rp2617453)) (by decide)⟩,
⟨p6273154,rename (Reached.reflect (rp2615734)) (by decide)⟩,
⟨p6273514,rename (Reached.reflect (rp2615374)) (by decide)⟩,
⟨p6312754,rename (Reached.reflect (rp2576134)) (by decide)⟩,
⟨p6314275,rename (Reached.reflect (rp2574613)) (by decide)⟩,
⟨p6317254,rename (Reached.reflect (rp2571634)) (by decide)⟩,
⟨p6341275,rename (Reached.reflect (rp2547613)) (by decide)⟩,
⟨p6341725,rename (Reached.reflect (rp2547163)) (by decide)⟩,
⟨p6347125,rename (Reached.reflect (rp2541763)) (by decide)⟩,
⟨p6347152,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2517436)))) (by decide)⟩,
⟨p6347512,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2157436)))) (by decide)⟩,
⟨p6357124,rename (Reached.reflect (rp2531764)) (by decide)⟩,
⟨p6371254,rename (Reached.reflect (rp2517634)) (by decide)⟩,
⟨p6371452,rename (Reached.reflect (rp2517436)) (by decide)⟩,
⟨p6371524,rename (Reached.reflect (rp2517364)) (by decide)⟩,
⟨p6374125,rename (Reached.reflect (rp2514763)) (by decide)⟩,
⟨p6374152,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2514736)))) (by decide)⟩,
⟨p6374512,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2154736)))) (by decide)⟩,
⟨p6415273,rename (Reached.reflect (rp2473615)) (by decide)⟩,
⟨p6415723,rename (Reached.reflect (rp2473165)) (by decide)⟩,
⟨p6417253,rename (Reached.reflect (rp2471635)) (by decide)⟩,
⟨p6451273,rename (Reached.reflect (rp2437615)) (by decide)⟩,
⟨p6451723,rename (Reached.reflect (rp2437165)) (by decide)⟩,
⟨p6457123,rename (Reached.reflect (rp2431765)) (by decide)⟩,
⟨p6471253,rename (Reached.reflect (rp2417635)) (by decide)⟩,
⟨p6471523,rename (Reached.reflect (rp2417365)) (by decide)⟩,
⟨p6475123,rename (Reached.reflect (rp2413765)) (by decide)⟩,
⟨p6713254,rename (Reached.reflect (Reached.transpose (rp2167453))) (by decide)⟩,
⟨p6713524,rename (Reached.reflect (Reached.transpose (rp2157463))) (by decide)⟩,
⟨p6714253,rename (Reached.reflect (Reached.transpose (rp2164753))) (by decide)⟩,
⟨p6714523,rename (Reached.reflect (Reached.transpose (rp2154763))) (by decide)⟩,
⟨p6721354,rename (Reached.reflect (Reached.transpose (rp2167534))) (by decide)⟩,
⟨p6721435,rename (Reached.reflect (rp2167453)) (by decide)⟩,
⟨p6721453,rename (Reached.reflect (Reached.transpose (rp2165734))) (by decide)⟩,
⟨p6721534,rename (Reached.reflect (Reached.transpose (rp2157634))) (by decide)⟩,
⟨p6723154,rename (Reached.reflect (rp2165734)) (by decide)⟩,
⟨p6723514,rename (Reached.reflect (Reached.transpose (rp2157436))) (by decide)⟩,
⟨p6724135,rename (Reached.reflect (rp2164753)) (by decide)⟩,
⟨p6724153,rename (Reached.reflect (Reached.transpose (rp2164735))) (by decide)⟩,
⟨p6724513,rename (Reached.reflect (Reached.transpose (rp2154736))) (by decide)⟩,
⟨p6725134,rename (Reached.reflect (Reached.transpose (rp2147635))) (by decide)⟩,
⟨p6731254,rename (Reached.reflect (rp2157634)) (by decide)⟩,
⟨p6731425,rename (Reached.reflect (rp2157463)) (by decide)⟩,
⟨p6731452,rename (Reached.reflect (rp2157436)) (by decide)⟩,
⟨p6731524,rename (Reached.reflect (Reached.transpose (rp2157364))) (by decide)⟩,
⟨p6734125,rename (Reached.reflect (rp2154763)) (by decide)⟩,
⟨p6734152,rename (Reached.reflect (rp2154736)) (by decide)⟩,
⟨p6734512,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp2154376)))) (by decide)⟩,
⟨p6735124,rename (Reached.reflect (Reached.transpose (rp2147365))) (by decide)⟩,
⟨p6741253,rename (Reached.reflect (rp2147635)) (by decide)⟩,
⟨p6741523,rename (Reached.reflect (rp2147365)) (by decide)⟩,
⟨p6745123,rename (Reached.reflect (Reached.transpose (rp2143765))) (by decide)⟩,
⟨p7214365,rename (Reached.reflect (Reached.transpose (rp1674523))) (by decide)⟩,
⟨p7214635,rename (Reached.reflect (Reached.transpose (rp1574623))) (by decide)⟩,
⟨p7215364,rename (Reached.reflect (Reached.transpose (rp1647523))) (by decide)⟩,
⟨p7215634,rename (Reached.reflect (Reached.transpose (rp1547623))) (by decide)⟩,
⟨p7241365,rename (Reached.reflect (rp1647523)) (by decide)⟩,
⟨p7246135,rename (Reached.reflect (Reached.transpose (rp1473625))) (by decide)⟩,
⟨p7251634,rename (Reached.reflect (Reached.transpose (rp1537624))) (by decide)⟩,
⟨p7256134,rename (Reached.reflect (Reached.transpose (rp1437625))) (by decide)⟩,
⟨p7314265,rename (Reached.reflect (rp1574623)) (by decide)⟩,
⟨p7315624,rename (Reached.reflect (Reached.transpose (rp1547263))) (by decide)⟩,
⟨p7341265,rename (Reached.reflect (rp1547623)) (by decide)⟩,
⟨p7341625,rename (Reached.reflect (rp1547263)) (by decide)⟩,
⟨p7346125,rename (Reached.reflect (Reached.transpose (rp1473265))) (by decide)⟩,
⟨p7351264,rename (Reached.reflect (rp1537624)) (by decide)⟩,
⟨p7415263,rename (Reached.reflect (rp1473625)) (by decide)⟩,
⟨p7415623,rename (Reached.reflect (rp1473265)) (by decide)⟩,
⟨p7451263,rename (Reached.reflect (rp1437625)) (by decide)⟩,
⟨p7456123,rename (Reached.reflect (Reached.transpose (rp1432765))) (by decide)⟩
]

def low7 : List (List ℕ) := table.map (fun p => word p.1)

theorem length7 (τ : Perm (Fin 7)) (h : word τ ∈ low7) : Reached τ := by
  obtain ⟨p,_,eq⟩ := List.mem_map.mp h
  exact rename p.2 eq
#print axioms length7
end PermanentMod.Frame41.Cert
