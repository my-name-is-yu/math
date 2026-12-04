import ClassesRead41
namespace PermanentMod.Frame41.Cert
open Equiv
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
private def p321 : Perm (Fin 3) := mkPerm (![2,1,0]) (![2,1,0]) (by decide) (by decide)

private theorem rp321 : Reached p321 := rename .triple (by decide)

private def p21543 : Perm (Fin 5) := mkPerm (![1,0,4,3,2]) (![1,0,4,3,2]) (by decide) (by decide)

private def p21543876 : Perm (Fin 8) := mkPerm (![1,0,4,3,2,7,6,5]) (![1,0,4,3,2,7,6,5]) (by decide) (by decide)

private theorem rp21543876 : Reached p21543876 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21543⟩ : Frame 5) (rp321)) (by decide)

private def p346125 : Perm (Fin 6) := mkPerm (![2,3,5,0,1,4]) (![3,4,0,1,5,2]) (by decide) (by decide)

private def p3412 : Perm (Fin 4) := mkPerm (![2,3,0,1]) (![2,3,0,1]) (by decide) (by decide)

private theorem rp346125 : Reached p346125 := .spiral (η:=p3412) (by unfold Classes39.Spiral.forbidden; decide) ⟨![0,1,3,4],by decide,by decide⟩ ⟨![(3,1),(3,2),(2,2),(4,1),(4,0),(5,0)],by decide,by decide⟩

private def p21 : Perm (Fin 2) := mkPerm (![1,0]) (![1,0]) (by decide) (by decide)

private def p21548736 : Perm (Fin 8) := mkPerm (![1,0,4,3,7,6,2,5]) (![1,0,6,3,2,7,5,4]) (by decide) (by decide)

private theorem rp21548736 : Reached p21548736 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (Reached.reflect (Reached.transpose (rp346125)))) (by decide)

private def p21584376 : Perm (Fin 8) := mkPerm (![1,0,4,7,3,2,6,5]) (![1,0,5,4,2,7,6,3]) (by decide) (by decide)

private theorem rp21584376 : Reached p21584376 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (Reached.transpose (Reached.reflect (rp346125)))) (by decide)

private def p246135 : Perm (Fin 6) := mkPerm (![1,3,5,0,2,4]) (![3,0,4,1,5,2]) (by decide) (by decide)

private theorem rp246135 : Reached p246135 := .spiral (η:=p3412) (by unfold Classes39.Spiral.forbidden; decide) ⟨![1,2,3,4],by decide,by decide⟩ ⟨![(3,0),(2,1),(2,0),(0,2),(1,2),(1,1)],by decide,by decide⟩

private def p21584736 : Perm (Fin 8) := mkPerm (![1,0,4,7,3,6,2,5]) (![1,0,6,4,2,7,5,3]) (by decide) (by decide)

private theorem rp21584736 : Reached p21584736 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (Reached.transpose (Reached.reflect (rp246135)))) (by decide)

private def p426513 : Perm (Fin 6) := mkPerm (![3,1,5,4,0,2]) (![4,1,5,0,3,2]) (by decide) (by decide)

private theorem rp426513 : Reached p426513 := .tiles ⟨0,1,4,by decide⟩ ⟨fun x => decide (x=(5,1)),![((5,0),0),((4,0),0),((5,1),0),((5,1),1),((4,1),0),((4,2),0)],by decide,by decide⟩

private def p21648735 : Perm (Fin 8) := mkPerm (![1,0,5,3,7,6,2,4]) (![1,0,6,3,7,2,5,4]) (by decide) (by decide)

private theorem rp21648735 : Reached p21648735 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (rp426513)) (by decide)

private def p21653874 : Perm (Fin 8) := mkPerm (![1,0,5,4,2,7,6,3]) (![1,0,4,7,3,2,6,5]) (by decide) (by decide)

private def p436152 : Perm (Fin 6) := mkPerm (![3,2,5,0,4,1]) (![3,5,1,0,4,2]) (by decide) (by decide)

private theorem rp436152 : Reached p436152 := .tiles ⟨2,4,5,by decide⟩ ⟨fun x => decide (x=(1,1)),![((1,1),0),((1,1),1),((1,2),0),((0,2),0),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p21658374 : Perm (Fin 8) := mkPerm (![1,0,5,4,7,2,6,3]) (![1,0,5,7,3,2,6,4]) (by decide) (by decide)

private theorem rp21658374 : Reached p21658374 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨2,by decide⟩,p21⟩ : Frame 2) (rp436152)) (by decide)

private def p2143 : Perm (Fin 4) := mkPerm (![1,0,3,2]) (![1,0,3,2]) (by decide) (by decide)

private theorem rp2143 : Reached p2143 := rename .pairs (by decide)

private def p2134 : Perm (Fin 4) := mkPerm (![1,0,2,3]) (![1,0,2,3]) (by decide) (by decide)

private def p21658734 : Perm (Fin 8) := mkPerm (![1,0,5,4,7,6,2,3]) (![1,0,6,7,3,2,5,4]) (by decide) (by decide)

private theorem rp21658734 : Reached p21658734 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨4,by decide⟩,p2134⟩ : Frame 4) (rp2143)) (by decide)

private def p21684375 : Perm (Fin 8) := mkPerm (![1,0,5,7,3,2,6,4]) (![1,0,5,4,7,2,6,3]) (by decide) (by decide)

private def p3142 : Perm (Fin 4) := mkPerm (![2,0,3,1]) (![1,3,0,2]) (by decide) (by decide)

private theorem rp3142 : Reached p3142 := .spiral (η:=p3142) (by unfold Classes39.Spiral.forbidden; decide) ⟨![0,1,2,3],by decide,by decide⟩ ⟨![(3,1),(4,1),(5,1),(4,0)],by decide,by decide⟩

private def p21685734 : Perm (Fin 8) := mkPerm (![1,0,5,7,4,6,2,3]) (![1,0,6,7,4,2,5,3]) (by decide) (by decide)

private theorem rp21685734 : Reached p21685734 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨4,by decide⟩,p2134⟩ : Frame 4) (Reached.reflect (rp3142))) (by decide)

private def p21743865 : Perm (Fin 8) := mkPerm (![1,0,6,3,2,7,5,4]) (![1,0,4,3,7,6,2,5]) (by decide) (by decide)

private def p21748365 : Perm (Fin 8) := mkPerm (![1,0,6,3,7,2,5,4]) (![1,0,5,3,7,6,2,4]) (by decide) (by decide)

private def p21753864 : Perm (Fin 8) := mkPerm (![1,0,6,4,2,7,5,3]) (![1,0,4,7,3,6,2,5]) (by decide) (by decide)

private def p21758634 : Perm (Fin 8) := mkPerm (![1,0,6,4,7,5,2,3]) (![1,0,6,7,3,5,2,4]) (by decide) (by decide)

private theorem rp21758634 : Reached p21758634 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨4,by decide⟩,p2134⟩ : Frame 4) (rp3142)) (by decide)

private def p21784365 : Perm (Fin 8) := mkPerm (![1,0,6,7,3,2,5,4]) (![1,0,5,4,7,6,2,3]) (by decide) (by decide)

private def p21784635 : Perm (Fin 8) := mkPerm (![1,0,6,7,3,5,2,4]) (![1,0,6,4,7,5,2,3]) (by decide) (by decide)

private def p21785364 : Perm (Fin 8) := mkPerm (![1,0,6,7,4,2,5,3]) (![1,0,5,7,4,6,2,3]) (by decide) (by decide)

private def p21785634 : Perm (Fin 8) := mkPerm (![1,0,6,7,4,5,2,3]) (![1,0,6,7,4,5,2,3]) (by decide) (by decide)

private theorem rp21785634 : Reached p21785634 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨4,by decide⟩,p2134⟩ : Frame 4) (Reached.reflect (rp2143))) (by decide)

private def p25143 : Perm (Fin 5) := mkPerm (![1,4,0,3,2]) (![2,0,4,3,1]) (by decide) (by decide)

private def p25143876 : Perm (Fin 8) := mkPerm (![1,4,0,3,2,7,6,5]) (![2,0,4,3,1,7,6,5]) (by decide) (by decide)

private theorem rp25143876 : Reached p25143876 := rename (Reached.enclose (⟨⟨5,by decide⟩,⟨5,by decide⟩,p25143⟩ : Frame 5) (rp321)) (by decide)

private def p25148376 : Perm (Fin 8) := mkPerm (![1,4,0,3,7,2,6,5]) (![2,0,5,3,1,7,6,4]) (by decide) (by decide)

private theorem rp25148376 : Reached p25148376 := .tiles ⟨1,3,5,by decide⟩ ⟨fun x => decide (x=(4,2)),![((3,0),0),((3,1),0),((2,2),0),((4,0),0),((5,1),0),((4,1),0),((4,2),0),((4,2),1)],by decide,by decide⟩

private def p25148736 : Perm (Fin 8) := mkPerm (![1,4,0,3,7,6,2,5]) (![2,0,6,3,1,7,5,4]) (by decide) (by decide)

private theorem rp25148736 : Reached p25148736 := .tiles ⟨1,3,6,by decide⟩ ⟨fun x => decide (x=(5,1)),![((3,0),0),((3,1),0),((2,2),0),((4,0),0),((5,1),0),((5,1),1),((4,1),0),((4,2),0)],by decide,by decide⟩

private def p25413 : Perm (Fin 5) := mkPerm (![1,4,3,0,2]) (![3,0,4,2,1]) (by decide) (by decide)

private def p25413876 : Perm (Fin 8) := mkPerm (![1,4,3,0,2,7,6,5]) (![3,0,4,2,1,7,6,5]) (by decide) (by decide)

private theorem rp25413876 : Reached p25413876 := rename (Reached.enclose (⟨⟨5,by decide⟩,⟨5,by decide⟩,p25413⟩ : Frame 5) (rp321)) (by decide)

private def p51732864 : Perm (Fin 8) := mkPerm (![4,0,6,2,1,7,5,3]) (![1,4,3,7,0,6,2,5]) (by decide) (by decide)

private theorem rp51732864 : Reached p51732864 := .tiles ⟨2,6,7,by decide⟩ ⟨fun x => decide (x=(0,2)),![((1,1),0),((0,1),0),((1,2),0),((0,2),0),((0,2),1),((3,0),0),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p25481736 : Perm (Fin 8) := mkPerm (![1,4,3,7,0,6,2,5]) (![4,0,6,2,1,7,5,3]) (by decide) (by decide)

private theorem rp25481736 : Reached p25481736 := rename (Reached.transpose (rp51732864)) (by decide)

private def p31584276 : Perm (Fin 8) := mkPerm (![2,0,4,7,3,1,6,5]) (![1,5,0,4,2,7,6,3]) (by decide) (by decide)

private theorem rp31584276 : Reached p31584276 := .tiles ⟨2,4,5,by decide⟩ ⟨fun x => decide (x=(2,2)),![((1,1),0),((0,1),0),((1,2),0),((3,0),0),((2,1),0),((2,0),0),((2,2),0),((2,2),1)],by decide,by decide⟩

private def p26153874 : Perm (Fin 8) := mkPerm (![1,5,0,4,2,7,6,3]) (![2,0,4,7,3,1,6,5]) (by decide) (by decide)

private theorem rp26153874 : Reached p26153874 := rename (Reached.transpose (rp31584276)) (by decide)

private def p26158734 : Perm (Fin 8) := mkPerm (![1,5,0,4,7,6,2,3]) (![2,0,6,7,3,1,5,4]) (by decide) (by decide)

private theorem rp26158734 : Reached p26158734 := .tiles ⟨1,3,6,by decide⟩ ⟨fun x => decide (x=(5,1)),![((3,0),0),((3,1),0),((2,2),0),((4,0),0),((5,1),0),((5,1),1),((4,1),0),((4,1),1)],by decide,by decide⟩

private def p31658274 : Perm (Fin 8) := mkPerm (![2,0,5,4,7,1,6,3]) (![1,5,0,7,3,2,6,4]) (by decide) (by decide)

private theorem rp31658274 : Reached p31658274 := .tiles ⟨4,6,7,by decide⟩ ⟨fun x => decide (x=(1,1)),![((1,0),0),((0,0),0),((1,1),0),((1,1),1),((1,2),0),((0,2),0),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p26184375 : Perm (Fin 8) := mkPerm (![1,5,0,7,3,2,6,4]) (![2,0,5,4,7,1,6,3]) (by decide) (by decide)

private theorem rp26184375 : Reached p26184375 := rename (Reached.transpose (rp31658274)) (by decide)

private def p42168537 : Perm (Fin 8) := mkPerm (![3,1,0,5,7,4,2,6]) (![2,1,6,0,5,3,7,4]) (by decide) (by decide)

private theorem rp42168537 : Reached p42168537 := .tiles ⟨3,5,6,by decide⟩ ⟨fun x => decide (x=(0,1)),![((1,1),0),((0,1),0),((0,1),1),((1,2),0),((3,0),0),((2,1),0),((2,0),0),((2,2),0)],by decide,by decide⟩

private def p26413875 : Perm (Fin 8) := mkPerm (![1,5,3,0,2,7,6,4]) (![3,0,4,2,7,1,6,5]) (by decide) (by decide)

private theorem rp26413875 : Reached p26413875 := rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp42168537))))) (by decide)

private def p41738265 : Perm (Fin 8) := mkPerm (![3,0,6,2,7,1,5,4]) (![1,5,3,0,7,6,2,4]) (by decide) (by decide)

private theorem rp41738265 : Reached p41738265 := .tiles ⟨0,3,5,by decide⟩ ⟨fun x => decide (x=(4,2)),![((3,1),0),((2,2),0),((5,0),0),((4,0),0),((5,1),0),((4,1),0),((4,2),0),((4,2),1)],by decide,by decide⟩

private def p26418735 : Perm (Fin 8) := mkPerm (![1,5,3,0,7,6,2,4]) (![3,0,6,2,7,1,5,4]) (by decide) (by decide)

private theorem rp26418735 : Reached p26418735 := rename (Reached.transpose (rp41738265)) (by decide)

private def p41683275 : Perm (Fin 8) := mkPerm (![3,0,5,7,2,1,6,4]) (![1,5,4,0,7,2,6,3]) (by decide) (by decide)

private theorem rp41683275 : Reached p41683275 := .tiles ⟨3,6,7,by decide⟩ ⟨fun x => decide (x=(0,2)),![((1,0),0),((0,0),0),((1,1),0),((1,2),0),((0,2),0),((0,2),1),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p26518374 : Perm (Fin 8) := mkPerm (![1,5,4,0,7,2,6,3]) (![3,0,5,7,2,1,6,4]) (by decide) (by decide)

private theorem rp26518374 : Reached p26518374 := rename (Reached.transpose (rp41683275)) (by decide)

private def p73481265 : Perm (Fin 8) := mkPerm (![6,2,3,7,0,1,5,4]) (![4,5,1,2,7,6,0,3]) (by decide) (by decide)

private theorem rp73481265 : Reached p73481265 := .tiles ⟨0,1,4,by decide⟩ ⟨fun x => decide (x=(4,2)),![((5,0),0),((4,0),0),((4,0),1),((5,1),0),((4,1),0),((4,1),1),((4,2),0),((4,2),1)],by decide,by decide⟩

private def p26518734 : Perm (Fin 8) := mkPerm (![1,5,4,0,7,6,2,3]) (![3,0,6,7,2,1,5,4]) (by decide) (by decide)

private theorem rp26518734 : Reached p26518734 := rename (Reached.reflect (rp73481265)) (by decide)

private def p26581734 : Perm (Fin 8) := mkPerm (![1,5,4,7,0,6,2,3]) (![4,0,6,7,2,1,5,3]) (by decide) (by decide)

private theorem rp26581734 : Reached p26581734 := .tiles ⟨3,5,6,by decide⟩ ⟨fun x => decide (x=(1,1)),![((1,0),0),((1,1),0),((1,1),1),((1,2),0),((0,2),0),((2,1),0),((2,0),0),((2,0),1)],by decide,by decide⟩

private def p26587134 : Perm (Fin 8) := mkPerm (![1,5,4,7,6,0,2,3]) (![5,0,6,7,2,1,4,3]) (by decide) (by decide)

private theorem rp26587134 : Reached p26587134 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨4,by decide⟩,p2134⟩ : Frame 4) (rp2143)) (by decide)

private def p26857134 : Perm (Fin 8) := mkPerm (![1,5,7,4,6,0,2,3]) (![5,0,6,7,3,1,4,2]) (by decide) (by decide)

private theorem rp26857134 : Reached p26857134 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨4,by decide⟩,p2134⟩ : Frame 4) (Reached.reflect (rp3142))) (by decide)

private def p2314 : Perm (Fin 4) := mkPerm (![1,2,0,3]) (![2,0,1,3]) (by decide) (by decide)

private def p27184365 : Perm (Fin 8) := mkPerm (![1,6,0,7,3,2,5,4]) (![2,0,5,4,7,6,1,3]) (by decide) (by decide)

private theorem rp27184365 : Reached p27184365 := rename (Reached.enclose (⟨⟨4,by decide⟩,⟨2,by decide⟩,p2314⟩ : Frame 4) (rp2143)) (by decide)

private def p27184635 : Perm (Fin 8) := mkPerm (![1,6,0,7,3,5,2,4]) (![2,0,6,4,7,5,1,3]) (by decide) (by decide)

private theorem rp27184635 : Reached p27184635 := rename (Reached.enclose (⟨⟨4,by decide⟩,⟨2,by decide⟩,p2314⟩ : Frame 4) (Reached.reflect (rp3142))) (by decide)

private def p27185364 : Perm (Fin 8) := mkPerm (![1,6,0,7,4,2,5,3]) (![2,0,5,7,4,6,1,3]) (by decide) (by decide)

private theorem rp27185364 : Reached p27185364 := rename (Reached.enclose (⟨⟨4,by decide⟩,⟨2,by decide⟩,p2314⟩ : Frame 4) (rp3142)) (by decide)

private def p27185634 : Perm (Fin 8) := mkPerm (![1,6,0,7,4,5,2,3]) (![2,0,6,7,4,5,1,3]) (by decide) (by decide)

private theorem rp27185634 : Reached p27185634 := rename (Reached.enclose (⟨⟨4,by decide⟩,⟨2,by decide⟩,p2314⟩ : Frame 4) (Reached.reflect (rp2143))) (by decide)

private def p43168527 : Perm (Fin 8) := mkPerm (![3,2,0,5,7,4,1,6]) (![2,6,1,0,5,3,7,4]) (by decide) (by decide)

private theorem rp43168527 : Reached p43168527 := .tiles ⟨3,5,6,by decide⟩ ⟨fun x => decide (x=(1,1)),![((1,1),0),((1,1),1),((0,1),0),((1,2),0),((3,0),0),((2,1),0),((2,0),0),((2,2),0)],by decide,by decide⟩

private def p27413865 : Perm (Fin 8) := mkPerm (![1,6,3,0,2,7,5,4]) (![3,0,4,2,7,6,1,5]) (by decide) (by decide)

private theorem rp27413865 : Reached p27413865 := rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp43168527))))) (by decide)

private def p41638725 : Perm (Fin 8) := mkPerm (![3,0,5,2,7,6,1,4]) (![1,6,3,0,7,2,5,4]) (by decide) (by decide)

private theorem rp41638725 : Reached p41638725 := .tiles ⟨0,3,6,by decide⟩ ⟨fun x => decide (x=(5,1)),![((3,1),0),((2,2),0),((5,0),0),((4,0),0),((5,1),0),((5,1),1),((4,1),0),((4,2),0)],by decide,by decide⟩

private def p27418365 : Perm (Fin 8) := mkPerm (![1,6,3,0,7,2,5,4]) (![3,0,5,2,7,6,1,4]) (by decide) (by decide)

private theorem rp27418365 : Reached p27418365 := rename (Reached.transpose (rp41638725)) (by decide)

private def p27586134 : Perm (Fin 8) := mkPerm (![1,6,4,7,5,0,2,3]) (![5,0,6,7,2,4,1,3]) (by decide) (by decide)

private theorem rp27586134 : Reached p27586134 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨4,by decide⟩,p2134⟩ : Frame 4) (rp3142)) (by decide)

private def p2341 : Perm (Fin 4) := mkPerm (![1,2,3,0]) (![3,0,1,2]) (by decide) (by decide)

private def p27814365 : Perm (Fin 8) := mkPerm (![1,6,7,0,3,2,5,4]) (![3,0,5,4,7,6,1,2]) (by decide) (by decide)

private theorem rp27814365 : Reached p27814365 := rename (Reached.enclose (⟨⟨4,by decide⟩,⟨2,by decide⟩,p2341⟩ : Frame 4) (rp2143)) (by decide)

private def p27814635 : Perm (Fin 8) := mkPerm (![1,6,7,0,3,5,2,4]) (![3,0,6,4,7,5,1,2]) (by decide) (by decide)

private theorem rp27814635 : Reached p27814635 := rename (Reached.enclose (⟨⟨4,by decide⟩,⟨2,by decide⟩,p2341⟩ : Frame 4) (Reached.reflect (rp3142))) (by decide)

private def p27815364 : Perm (Fin 8) := mkPerm (![1,6,7,0,4,2,5,3]) (![3,0,5,7,4,6,1,2]) (by decide) (by decide)

private theorem rp27815364 : Reached p27815364 := rename (Reached.enclose (⟨⟨4,by decide⟩,⟨2,by decide⟩,p2341⟩ : Frame 4) (rp3142)) (by decide)

private def p27815634 : Perm (Fin 8) := mkPerm (![1,6,7,0,4,5,2,3]) (![3,0,6,7,4,5,1,2]) (by decide) (by decide)

private theorem rp27815634 : Reached p27815634 := rename (Reached.enclose (⟨⟨4,by decide⟩,⟨2,by decide⟩,p2341⟩ : Frame 4) (Reached.reflect (rp2143))) (by decide)

private def p51648723 : Perm (Fin 8) := mkPerm (![4,0,5,3,7,6,1,2]) (![1,6,7,3,0,2,5,4]) (by decide) (by decide)

private theorem rp51648723 : Reached p51648723 := .tiles ⟨0,3,6,by decide⟩ ⟨fun x => decide (x=(5,1)),![((3,1),0),((2,2),0),((5,0),0),((4,0),0),((5,1),0),((5,1),1),((4,1),0),((4,1),1)],by decide,by decide⟩

private def p27841365 : Perm (Fin 8) := mkPerm (![1,6,7,3,0,2,5,4]) (![4,0,5,3,7,6,1,2]) (by decide) (by decide)

private theorem rp27841365 : Reached p27841365 := rename (Reached.transpose (rp51648723)) (by decide)

private def p27856134 : Perm (Fin 8) := mkPerm (![1,6,7,4,5,0,2,3]) (![5,0,6,7,3,4,1,2]) (by decide) (by decide)

private theorem rp27856134 : Reached p27856134 := rename (Reached.enclose (⟨⟨1,by decide⟩,⟨4,by decide⟩,p2134⟩ : Frame 4) (Reached.reflect (rp2143))) (by decide)

private def p31542876 : Perm (Fin 8) := mkPerm (![2,0,4,3,1,7,6,5]) (![1,4,0,3,2,7,6,5]) (by decide) (by decide)

private def p31642875 : Perm (Fin 8) := mkPerm (![2,0,5,3,1,7,6,4]) (![1,4,0,3,7,2,6,5]) (by decide) (by decide)

private def p31658724 : Perm (Fin 8) := mkPerm (![2,0,5,4,7,6,1,3]) (![1,6,0,7,3,2,5,4]) (by decide) (by decide)

private def p31685724 : Perm (Fin 8) := mkPerm (![2,0,5,7,4,6,1,3]) (![1,6,0,7,4,2,5,3]) (by decide) (by decide)

private def p31742865 : Perm (Fin 8) := mkPerm (![2,0,6,3,1,7,5,4]) (![1,4,0,3,7,6,2,5]) (by decide) (by decide)

private def p31758624 : Perm (Fin 8) := mkPerm (![2,0,6,4,7,5,1,3]) (![1,6,0,7,3,5,2,4]) (by decide) (by decide)

private def p31784265 : Perm (Fin 8) := mkPerm (![2,0,6,7,3,1,5,4]) (![1,5,0,4,7,6,2,3]) (by decide) (by decide)

private def p31785624 : Perm (Fin 8) := mkPerm (![2,0,6,7,4,5,1,3]) (![1,6,0,7,4,5,2,3]) (by decide) (by decide)

private def p32154876 : Perm (Fin 8) := mkPerm (![2,1,0,4,3,7,6,5]) (![2,1,0,4,3,7,6,5]) (by decide) (by decide)

private theorem rp32154876 : Reached p32154876 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p21543⟩ : Frame 5) (rp321)) (by decide)

private def p32158476 : Perm (Fin 8) := mkPerm (![2,1,0,4,7,3,6,5]) (![2,1,0,5,3,7,6,4]) (by decide) (by decide)

private theorem rp32158476 : Reached p32158476 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p25143⟩ : Frame 5) (rp321)) (by decide)

private def p32158746 : Perm (Fin 8) := mkPerm (![2,1,0,4,7,6,3,5]) (![2,1,0,6,3,7,5,4]) (by decide) (by decide)

private theorem rp32158746 : Reached p32158746 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p25413⟩ : Frame 5) (rp321)) (by decide)

private def p32164875 : Perm (Fin 8) := mkPerm (![2,1,0,5,3,7,6,4]) (![2,1,0,4,7,3,6,5]) (by decide) (by decide)

private def p32165487 : Perm (Fin 8) := mkPerm (![2,1,0,5,4,3,7,6]) (![2,1,0,5,4,3,7,6]) (by decide) (by decide)

private def p32165847 : Perm (Fin 8) := mkPerm (![2,1,0,5,4,7,3,6]) (![2,1,0,6,4,3,7,5]) (by decide) (by decide)

private def p32541 : Perm (Fin 5) := mkPerm (![2,1,4,3,0]) (![4,1,0,3,2]) (by decide) (by decide)

private def p32165874 : Perm (Fin 8) := mkPerm (![2,1,0,5,4,7,6,3]) (![2,1,0,7,4,3,6,5]) (by decide) (by decide)

private theorem rp32165874 : Reached p32165874 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p32541⟩ : Frame 5) (rp321)) (by decide)

private def p35142 : Perm (Fin 5) := mkPerm (![2,4,0,3,1]) (![2,4,0,3,1]) (by decide) (by decide)

private def p32168475 : Perm (Fin 8) := mkPerm (![2,1,0,5,7,3,6,4]) (![2,1,0,5,7,3,6,4]) (by decide) (by decide)

private theorem rp32168475 : Reached p32168475 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p35142⟩ : Frame 5) (rp321)) (by decide)

private def p32168547 : Perm (Fin 8) := mkPerm (![2,1,0,5,7,4,3,6]) (![2,1,0,6,5,3,7,4]) (by decide) (by decide)

private def p35241 : Perm (Fin 5) := mkPerm (![2,4,1,3,0]) (![4,2,0,3,1]) (by decide) (by decide)

private def p32168574 : Perm (Fin 8) := mkPerm (![2,1,0,5,7,4,6,3]) (![2,1,0,7,5,3,6,4]) (by decide) (by decide)

private theorem rp32168574 : Reached p32168574 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p35241⟩ : Frame 5) (rp321)) (by decide)

private def p35412 : Perm (Fin 5) := mkPerm (![2,4,3,0,1]) (![3,4,0,2,1]) (by decide) (by decide)

private def p32168745 : Perm (Fin 8) := mkPerm (![2,1,0,5,7,6,3,4]) (![2,1,0,6,7,3,5,4]) (by decide) (by decide)

private theorem rp32168745 : Reached p32168745 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p35412⟩ : Frame 5) (rp321)) (by decide)

private def p32174865 : Perm (Fin 8) := mkPerm (![2,1,0,6,3,7,5,4]) (![2,1,0,4,7,6,3,5]) (by decide) (by decide)

private def p32175486 : Perm (Fin 8) := mkPerm (![2,1,0,6,4,3,7,5]) (![2,1,0,5,4,7,3,6]) (by decide) (by decide)

private def p42513 : Perm (Fin 5) := mkPerm (![3,1,4,0,2]) (![3,1,4,0,2]) (by decide) (by decide)

private def p32175846 : Perm (Fin 8) := mkPerm (![2,1,0,6,4,7,3,5]) (![2,1,0,6,4,7,3,5]) (by decide) (by decide)

private theorem rp32175846 : Reached p32175846 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p42513⟩ : Frame 5) (rp321)) (by decide)

private def p42531 : Perm (Fin 5) := mkPerm (![3,1,4,2,0]) (![4,1,3,0,2]) (by decide) (by decide)

private def p32175864 : Perm (Fin 8) := mkPerm (![2,1,0,6,4,7,5,3]) (![2,1,0,7,4,6,3,5]) (by decide) (by decide)

private theorem rp32175864 : Reached p32175864 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p42531⟩ : Frame 5) (rp321)) (by decide)

private def p32176485 : Perm (Fin 8) := mkPerm (![2,1,0,6,5,3,7,4]) (![2,1,0,5,7,4,3,6]) (by decide) (by decide)

private def p43512 : Perm (Fin 5) := mkPerm (![3,2,4,0,1]) (![3,4,1,0,2]) (by decide) (by decide)

private def p32176845 : Perm (Fin 8) := mkPerm (![2,1,0,6,5,7,3,4]) (![2,1,0,6,7,4,3,5]) (by decide) (by decide)

private theorem rp32176845 : Reached p32176845 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p43512⟩ : Frame 5) (rp321)) (by decide)

private def p32178465 : Perm (Fin 8) := mkPerm (![2,1,0,6,7,3,5,4]) (![2,1,0,5,7,6,3,4]) (by decide) (by decide)

private def p32178546 : Perm (Fin 8) := mkPerm (![2,1,0,6,7,4,3,5]) (![2,1,0,6,5,7,3,4]) (by decide) (by decide)

private def p45231 : Perm (Fin 5) := mkPerm (![3,4,1,2,0]) (![4,2,3,0,1]) (by decide) (by decide)

private def p32178564 : Perm (Fin 8) := mkPerm (![2,1,0,6,7,4,5,3]) (![2,1,0,7,5,6,3,4]) (by decide) (by decide)

private theorem rp32178564 : Reached p32178564 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p45231⟩ : Frame 5) (rp321)) (by decide)

private def p45312 : Perm (Fin 5) := mkPerm (![3,4,2,0,1]) (![3,4,2,0,1]) (by decide) (by decide)

private def p32178645 : Perm (Fin 8) := mkPerm (![2,1,0,6,7,5,3,4]) (![2,1,0,6,7,5,3,4]) (by decide) (by decide)

private theorem rp32178645 : Reached p32178645 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p45312⟩ : Frame 5) (rp321)) (by decide)

private def p32185476 : Perm (Fin 8) := mkPerm (![2,1,0,7,4,3,6,5]) (![2,1,0,5,4,7,6,3]) (by decide) (by decide)

private def p32185746 : Perm (Fin 8) := mkPerm (![2,1,0,7,4,6,3,5]) (![2,1,0,6,4,7,5,3]) (by decide) (by decide)

private def p32186475 : Perm (Fin 8) := mkPerm (![2,1,0,7,5,3,6,4]) (![2,1,0,5,7,4,6,3]) (by decide) (by decide)

private def p32186745 : Perm (Fin 8) := mkPerm (![2,1,0,7,5,6,3,4]) (![2,1,0,6,7,4,5,3]) (by decide) (by decide)

private def p32514876 : Perm (Fin 8) := mkPerm (![2,1,4,0,3,7,6,5]) (![3,1,0,4,2,7,6,5]) (by decide) (by decide)

private def p42173865 : Perm (Fin 8) := mkPerm (![3,1,0,6,2,7,5,4]) (![2,1,4,0,7,6,3,5]) (by decide) (by decide)

private theorem rp42173865 : Reached p42173865 := .window ⟨![0,1,2],by decide,by decide⟩ ⟨![(3,0),(2,1),(2,0),(3,1),(2,2),(5,0),(4,0),(4,1)],by decide,by decide⟩

private def p32518746 : Perm (Fin 8) := mkPerm (![2,1,4,0,7,6,3,5]) (![3,1,0,6,2,7,5,4]) (by decide) (by decide)

private theorem rp32518746 : Reached p32518746 := rename (Reached.transpose (rp42173865)) (by decide)

private def p32541876 : Perm (Fin 8) := mkPerm (![2,1,4,3,0,7,6,5]) (![4,1,0,3,2,7,6,5]) (by decide) (by decide)

private def p4132 : Perm (Fin 4) := mkPerm (![3,0,2,1]) (![1,3,2,0]) (by decide) (by decide)

private def p32548176 : Perm (Fin 8) := mkPerm (![2,1,4,3,7,0,6,5]) (![5,1,0,3,2,7,6,4]) (by decide) (by decide)

private theorem rp32548176 : Reached p32548176 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨1,by decide⟩,p4132⟩ : Frame 4) (rp2143)) (by decide)

private def p32548716 : Perm (Fin 8) := mkPerm (![2,1,4,3,7,6,0,5]) (![6,1,0,3,2,7,5,4]) (by decide) (by decide)

private def p52173864 : Perm (Fin 8) := mkPerm (![4,1,0,6,2,7,5,3]) (![2,1,4,7,0,6,3,5]) (by decide) (by decide)

private theorem rp52173864 : Reached p52173864 := .tiles ⟨3,6,7,by decide⟩ ⟨fun x => decide (x=(0,1)),![((1,1),0),((0,1),0),((0,1),1),((1,2),0),((0,2),0),((3,0),0),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p32581746 : Perm (Fin 8) := mkPerm (![2,1,4,7,0,6,3,5]) (![4,1,0,6,2,7,5,3]) (by decide) (by decide)

private theorem rp32581746 : Reached p32581746 := rename (Reached.transpose (rp52173864)) (by decide)

private def p32584176 : Perm (Fin 8) := mkPerm (![2,1,4,7,3,0,6,5]) (![5,1,0,4,2,7,6,3]) (by decide) (by decide)

private theorem rp32584176 : Reached p32584176 := .tiles ⟨2,4,5,by decide⟩ ⟨fun x => decide (x=(1,1) ∨ x=(2,2)),![((1,1),0),((1,1),1),((1,2),0),((3,0),0),((2,1),0),((2,0),0),((2,2),0),((2,2),1)],by decide,by decide⟩

private def p32615847 : Perm (Fin 8) := mkPerm (![2,1,5,0,4,7,3,6]) (![3,1,0,6,4,2,7,5]) (by decide) (by decide)

private def p32615874 : Perm (Fin 8) := mkPerm (![2,1,5,0,4,7,6,3]) (![3,1,0,7,4,2,6,5]) (by decide) (by decide)

private theorem rp32615874 : Reached p32615874 := .tiles ⟨2,4,7,by decide⟩ ⟨fun x => decide (x=(3,0) ∨ x=(5,1)),![((3,0),0),((3,0),1),((3,1),0),((2,2),0),((4,0),0),((5,1),0),((5,1),1),((4,1),0)],by decide,by decide⟩

private def p42168375 : Perm (Fin 8) := mkPerm (![3,1,0,5,7,2,6,4]) (![2,1,5,0,7,3,6,4]) (by decide) (by decide)

private theorem rp42168375 : Reached p42168375 := .tiles ⟨4,6,7,by decide⟩ ⟨fun x => decide (x=(0,0)),![((1,0),0),((0,0),0),((0,0),1),((1,1),0),((1,2),0),((0,2),0),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p32618475 : Perm (Fin 8) := mkPerm (![2,1,5,0,7,3,6,4]) (![3,1,0,5,7,2,6,4]) (by decide) (by decide)

private theorem rp32618475 : Reached p32618475 := rename (Reached.transpose (rp42168375)) (by decide)

private def p42178365 : Perm (Fin 8) := mkPerm (![3,1,0,6,7,2,5,4]) (![2,1,5,0,7,6,3,4]) (by decide) (by decide)

private theorem rp42178365 : Reached p42178365 := .window ⟨![0,1,2],by decide,by decide⟩ ⟨![(3,0),(2,1),(2,0),(3,1),(3,2),(2,2),(4,0),(4,1)],by decide,by decide⟩

private def p32618745 : Perm (Fin 8) := mkPerm (![2,1,5,0,7,6,3,4]) (![3,1,0,6,7,2,5,4]) (by decide) (by decide)

private theorem rp32618745 : Reached p32618745 := rename (Reached.transpose (rp42178365)) (by decide)

private def p32641875 : Perm (Fin 8) := mkPerm (![2,1,5,3,0,7,6,4]) (![4,1,0,3,7,2,6,5]) (by decide) (by decide)

private def p32651487 : Perm (Fin 8) := mkPerm (![2,1,5,4,0,3,7,6]) (![4,1,0,5,3,2,7,6]) (by decide) (by decide)

private def p67348125 : Perm (Fin 8) := mkPerm (![5,6,2,3,7,0,1,4]) (![5,6,2,3,7,0,1,4]) (by decide) (by decide)

private theorem rp67348125 : Reached p67348125 := .tiles ⟨0,2,5,by decide⟩ ⟨fun _ => false,![((5,0),0),((5,0),1),((4,0),0),((4,0),1),((5,1),0),((4,1),0),((4,1),1),((4,2),0)],by decide,by decide⟩

private def p32651874 : Perm (Fin 8) := mkPerm (![2,1,5,4,0,7,6,3]) (![4,1,0,7,3,2,6,5]) (by decide) (by decide)

private theorem rp32651874 : Reached p32651874 := rename (Reached.reflect (rp67348125)) (by decide)

private def p32658174 : Perm (Fin 8) := mkPerm (![2,1,5,4,7,0,6,3]) (![5,1,0,7,3,2,6,4]) (by decide) (by decide)

private theorem rp32658174 : Reached p32658174 := .tiles ⟨4,6,7,by decide⟩ ⟨fun x => decide (x=(1,0) ∨ x=(1,1)),![((1,0),0),((1,0),1),((1,1),0),((1,1),1),((1,2),0),((0,2),0),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p32658714 : Perm (Fin 8) := mkPerm (![2,1,5,4,7,6,0,3]) (![6,1,0,7,3,2,5,4]) (by decide) (by decide)

private def p32681745 : Perm (Fin 8) := mkPerm (![2,1,5,7,0,6,3,4]) (![4,1,0,6,7,2,5,3]) (by decide) (by decide)

private theorem rp32681745 : Reached p32681745 := .tiles ⟨3,5,6,by decide⟩ ⟨fun x => decide (x=(1,0)),![((1,0),0),((1,0),1),((1,1),0),((1,2),0),((0,2),0),((2,1),0),((2,0),0),((2,0),1)],by decide,by decide⟩

private def p32685714 : Perm (Fin 8) := mkPerm (![2,1,5,7,4,6,0,3]) (![6,1,0,7,4,2,5,3]) (by decide) (by decide)

private def p67312854 : Perm (Fin 8) := mkPerm (![5,6,2,0,1,7,4,3]) (![3,4,2,7,6,0,1,5]) (by decide) (by decide)

private theorem rp67312854 : Reached p67312854 := .tiles ⟨0,2,3,by decide⟩ ⟨fun x => decide (x=(2,2)),![((3,0),0),((3,0),1),((2,1),0),((2,0),0),((2,0),1),((3,1),0),((2,2),0),((2,2),1)],by decide,by decide⟩

private def p32687145 : Perm (Fin 8) := mkPerm (![2,1,5,7,6,0,3,4]) (![5,1,0,6,7,2,4,3]) (by decide) (by decide)

private theorem rp32687145 : Reached p32687145 := rename (Reached.reflect (rp67312854)) (by decide)

private def p32716485 : Perm (Fin 8) := mkPerm (![2,1,6,0,5,3,7,4]) (![3,1,0,5,7,4,2,6]) (by decide) (by decide)

private def p32716845 : Perm (Fin 8) := mkPerm (![2,1,6,0,5,7,3,4]) (![3,1,0,6,7,4,2,5]) (by decide) (by decide)

private theorem rp32716845 : Reached p32716845 := .tiles ⟨2,4,6,by decide⟩ ⟨fun x => decide (x=(3,0)),![((3,0),0),((3,0),1),((3,1),0),((2,2),0),((4,0),0),((5,1),0),((4,1),0),((4,1),1)],by decide,by decide⟩

private def p32718564 : Perm (Fin 8) := mkPerm (![2,1,6,0,7,4,5,3]) (![3,1,0,7,5,6,2,4]) (by decide) (by decide)

private theorem rp32718564 : Reached p32718564 := .tiles ⟨2,5,7,by decide⟩ ⟨fun x => decide (x=(1,0)),![((1,0),0),((1,0),1),((1,2),0),((0,2),0),((3,0),0),((2,1),0),((2,1),1),((2,0),0)],by decide,by decide⟩

private def p32718645 : Perm (Fin 8) := mkPerm (![2,1,6,0,7,5,3,4]) (![3,1,0,6,7,5,2,4]) (by decide) (by decide)

private theorem rp32718645 : Reached p32718645 := .tiles ⟨2,5,6,by decide⟩ ⟨fun x => decide (x=(1,0)),![((1,0),0),((1,0),1),((1,2),0),((0,2),0),((3,0),0),((2,1),0),((2,0),0),((2,0),1)],by decide,by decide⟩

private def p32741865 : Perm (Fin 8) := mkPerm (![2,1,6,3,0,7,5,4]) (![4,1,0,3,7,6,2,5]) (by decide) (by decide)

private theorem rp32741865 : Reached p32741865 := .tiles ⟨2,3,4,by decide⟩ ⟨fun x => decide (x=(1,1) ∨ x=(2,2)),![((1,1),0),((1,1),1),((3,0),0),((2,1),0),((2,0),0),((3,1),0),((2,2),0),((2,2),1)],by decide,by decide⟩

private def p32751486 : Perm (Fin 8) := mkPerm (![2,1,6,4,0,3,7,5]) (![4,1,0,5,3,7,2,6]) (by decide) (by decide)

private def p52174836 : Perm (Fin 8) := mkPerm (![4,1,0,6,3,7,2,5]) (![2,1,6,4,0,7,3,5]) (by decide) (by decide)

private theorem rp52174836 : Reached p52174836 := .tiles ⟨0,4,6,by decide⟩ ⟨fun x => decide (x=(2,2)),![((3,1),0),((2,2),0),((2,2),1),((5,0),0),((4,0),0),((5,1),0),((4,1),0),((4,2),0)],by decide,by decide⟩

private def p32751846 : Perm (Fin 8) := mkPerm (![2,1,6,4,0,7,3,5]) (![4,1,0,6,3,7,2,5]) (by decide) (by decide)

private theorem rp32751846 : Reached p32751846 := rename (Reached.transpose (rp52174836)) (by decide)

private def p32758614 : Perm (Fin 8) := mkPerm (![2,1,6,4,7,5,0,3]) (![6,1,0,7,3,5,2,4]) (by decide) (by decide)

private def p67238154 : Perm (Fin 8) := mkPerm (![5,6,1,2,7,0,4,3]) (![5,2,3,7,6,0,1,4]) (by decide) (by decide)

private theorem rp67238154 : Reached p67238154 := .tiles ⟨0,2,5,by decide⟩ ⟨fun x => decide (x=(4,2)),![((5,0),0),((5,0),1),((4,0),0),((4,0),1),((5,1),0),((4,1),0),((4,2),0),((4,2),1)],by decide,by decide⟩

private def p32761845 : Perm (Fin 8) := mkPerm (![2,1,6,5,0,7,3,4]) (![4,1,0,6,7,3,2,5]) (by decide) (by decide)

private theorem rp32761845 : Reached p32761845 := rename (Reached.reflect (rp67238154)) (by decide)

private def p67231854 : Perm (Fin 8) := mkPerm (![5,6,1,2,0,7,4,3]) (![4,2,3,7,6,0,1,5]) (by decide) (by decide)

private theorem rp67231854 : Reached p67231854 := .tiles ⟨0,2,4,by decide⟩ ⟨fun x => decide (x=(2,2)),![((3,0),0),((3,0),1),((2,1),0),((2,1),1),((2,0),0),((3,1),0),((2,2),0),((2,2),1)],by decide,by decide⟩

private def p32768145 : Perm (Fin 8) := mkPerm (![2,1,6,5,7,0,3,4]) (![5,1,0,6,7,3,2,4]) (by decide) (by decide)

private theorem rp32768145 : Reached p32768145 := rename (Reached.reflect (rp67231854)) (by decide)

private def p67218534 : Perm (Fin 8) := mkPerm (![5,6,1,0,7,4,2,3]) (![3,2,6,7,5,0,1,4]) (by decide) (by decide)

private theorem rp67218534 : Reached p67218534 := .tiles ⟨0,5,6,by decide⟩ ⟨fun x => decide (x=(2,2)),![((3,1),0),((3,2),0),((2,2),0),((2,2),1),((5,0),0),((4,0),0),((4,1),0),((4,1),1)],by decide,by decide⟩

private def p32781465 : Perm (Fin 8) := mkPerm (![2,1,6,7,0,3,5,4]) (![4,1,0,5,7,6,2,3]) (by decide) (by decide)

private theorem rp32781465 : Reached p32781465 := rename (Reached.reflect (rp67218534)) (by decide)

private def p67218453 : Perm (Fin 8) := mkPerm (![5,6,1,0,7,3,4,2]) (![3,2,7,5,6,0,1,4]) (by decide) (by decide)

private theorem rp67218453 : Reached p67218453 := .tiles ⟨0,5,7,by decide⟩ ⟨fun x => decide (x=(2,2)),![((3,1),0),((3,2),0),((2,2),0),((2,2),1),((5,0),0),((4,0),0),((4,0),1),((4,1),0)],by decide,by decide⟩

private def p32781546 : Perm (Fin 8) := mkPerm (![2,1,6,7,0,4,3,5]) (![4,1,0,6,5,7,2,3]) (by decide) (by decide)

private theorem rp32781546 : Reached p32781546 := rename (Reached.reflect (rp67218453)) (by decide)

private def p32781564 : Perm (Fin 8) := mkPerm (![2,1,6,7,0,4,5,3]) (![4,1,0,7,5,6,2,3]) (by decide) (by decide)

private theorem rp32781564 : Reached p32781564 := .tiles ⟨2,5,7,by decide⟩ ⟨fun x => decide (x=(3,0)),![((3,0),0),((3,0),1),((3,1),0),((3,2),0),((2,2),0),((4,0),0),((4,0),1),((4,1),0)],by decide,by decide⟩

private def p32781645 : Perm (Fin 8) := mkPerm (![2,1,6,7,0,5,3,4]) (![4,1,0,6,7,5,2,3]) (by decide) (by decide)

private theorem rp32781645 : Reached p32781645 := .tiles ⟨2,5,6,by decide⟩ ⟨fun x => decide (x=(3,0)),![((3,0),0),((3,0),1),((3,1),0),((3,2),0),((2,2),0),((4,0),0),((4,1),0),((4,1),1)],by decide,by decide⟩

private def p32784165 : Perm (Fin 8) := mkPerm (![2,1,6,7,3,0,5,4]) (![5,1,0,4,7,6,2,3]) (by decide) (by decide)

private theorem rp32784165 : Reached p32784165 := .tiles ⟨2,4,5,by decide⟩ ⟨fun x => decide (x=(1,1) ∨ x=(2,2)),![((1,1),0),((1,1),1),((3,0),0),((3,0),1),((2,1),0),((2,0),0),((2,2),0),((2,2),1)],by decide,by decide⟩

private def p32784615 : Perm (Fin 8) := mkPerm (![2,1,6,7,3,5,0,4]) (![6,1,0,4,7,5,2,3]) (by decide) (by decide)

private def p62175834 : Perm (Fin 8) := mkPerm (![5,1,0,6,4,7,2,3]) (![2,1,6,7,4,0,3,5]) (by decide) (by decide)

private theorem rp62175834 : Reached p62175834 := .tiles ⟨0,4,6,by decide⟩ ⟨fun x => decide (x=(2,2)),![((3,1),0),((2,2),0),((2,2),1),((5,0),0),((4,0),0),((5,1),0),((4,1),0),((4,1),1)],by decide,by decide⟩

private def p32785146 : Perm (Fin 8) := mkPerm (![2,1,6,7,4,0,3,5]) (![5,1,0,6,4,7,2,3]) (by decide) (by decide)

private theorem rp32785146 : Reached p32785146 := rename (Reached.transpose (rp62175834)) (by decide)

private def p32785614 : Perm (Fin 8) := mkPerm (![2,1,6,7,4,5,0,3]) (![6,1,0,7,4,5,2,3]) (by decide) (by decide)

private def p62178534 : Perm (Fin 8) := mkPerm (![5,1,0,6,7,4,2,3]) (![2,1,6,7,5,0,3,4]) (by decide) (by decide)

private theorem rp62178534 : Reached p62178534 := .tiles ⟨0,5,6,by decide⟩ ⟨fun x => decide (x=(0,2)),![((1,2),0),((0,2),0),((0,2),1),((3,0),0),((3,0),1),((2,1),0),((2,0),0),((2,0),1)],by decide,by decide⟩

private def p32786145 : Perm (Fin 8) := mkPerm (![2,1,6,7,5,0,3,4]) (![5,1,0,6,7,4,2,3]) (by decide) (by decide)

private theorem rp32786145 : Reached p32786145 := rename (Reached.transpose (rp62178534)) (by decide)

private def p32815476 : Perm (Fin 8) := mkPerm (![2,1,7,0,4,3,6,5]) (![3,1,0,5,4,7,6,2]) (by decide) (by decide)

private def p3241 : Perm (Fin 4) := mkPerm (![2,1,3,0]) (![3,1,0,2]) (by decide) (by decide)

private def p32815746 : Perm (Fin 8) := mkPerm (![2,1,7,0,4,6,3,5]) (![3,1,0,6,4,7,5,2]) (by decide) (by decide)

private theorem rp32815746 : Reached p32815746 := rename (Reached.enclose (⟨⟨4,by decide⟩,⟨3,by decide⟩,p3241⟩ : Frame 4) (Reached.reflect (rp3142))) (by decide)

private def p32816475 : Perm (Fin 8) := mkPerm (![2,1,7,0,5,3,6,4]) (![3,1,0,5,7,4,6,2]) (by decide) (by decide)

private theorem rp32816475 : Reached p32816475 := rename (Reached.enclose (⟨⟨4,by decide⟩,⟨3,by decide⟩,p3241⟩ : Frame 4) (rp3142)) (by decide)

private def p32816745 : Perm (Fin 8) := mkPerm (![2,1,7,0,5,6,3,4]) (![3,1,0,6,7,4,5,2]) (by decide) (by decide)

private theorem rp32816745 : Reached p32816745 := rename (Reached.enclose (⟨⟨4,by decide⟩,⟨3,by decide⟩,p3241⟩ : Frame 4) (Reached.reflect (rp2143))) (by decide)

private def p32851476 : Perm (Fin 8) := mkPerm (![2,1,7,4,0,3,6,5]) (![4,1,0,5,3,7,6,2]) (by decide) (by decide)

private def p62178453 : Perm (Fin 8) := mkPerm (![5,1,0,6,7,3,4,2]) (![2,1,7,5,6,0,3,4]) (by decide) (by decide)

private theorem rp62178453 : Reached p62178453 := .tiles ⟨0,5,7,by decide⟩ ⟨fun x => decide (x=(0,2)),![((1,2),0),((0,2),0),((0,2),1),((3,0),0),((3,0),1),((2,1),0),((2,1),1),((2,0),0)],by decide,by decide⟩

private def p32867145 : Perm (Fin 8) := mkPerm (![2,1,7,5,6,0,3,4]) (![5,1,0,6,7,3,4,2]) (by decide) (by decide)

private theorem rp32867145 : Reached p32867145 := rename (Reached.transpose (rp62178453)) (by decide)

private def p35142876 : Perm (Fin 8) := mkPerm (![2,4,0,3,1,7,6,5]) (![2,4,0,3,1,7,6,5]) (by decide) (by decide)

private def p35184276 : Perm (Fin 8) := mkPerm (![2,4,0,7,3,1,6,5]) (![2,5,0,4,1,7,6,3]) (by decide) (by decide)

private def p35214876 : Perm (Fin 8) := mkPerm (![2,4,1,0,3,7,6,5]) (![3,2,0,4,1,7,6,5]) (by decide) (by decide)

private def p35218476 : Perm (Fin 8) := mkPerm (![2,4,1,0,7,3,6,5]) (![3,2,0,5,1,7,6,4]) (by decide) (by decide)

private def p35241876 : Perm (Fin 8) := mkPerm (![2,4,1,3,0,7,6,5]) (![4,2,0,3,1,7,6,5]) (by decide) (by decide)

private def p35248176 : Perm (Fin 8) := mkPerm (![2,4,1,3,7,0,6,5]) (![5,2,0,3,1,7,6,4]) (by decide) (by decide)

private def p35248716 : Perm (Fin 8) := mkPerm (![2,4,1,3,7,6,0,5]) (![6,2,0,3,1,7,5,4]) (by decide) (by decide)

private def p35281476 : Perm (Fin 8) := mkPerm (![2,4,1,7,0,3,6,5]) (![4,2,0,5,1,7,6,3]) (by decide) (by decide)

private def p54172863 : Perm (Fin 8) := mkPerm (![4,3,0,6,1,7,5,2]) (![2,4,7,1,0,6,3,5]) (by decide) (by decide)

private theorem rp54172863 : Reached p54172863 := .tiles ⟨3,6,7,by decide⟩ ⟨fun x => decide (x=(1,1)),![((1,1),0),((1,1),1),((0,1),0),((1,2),0),((0,2),0),((3,0),0),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p35287146 : Perm (Fin 8) := mkPerm (![2,4,1,7,6,0,3,5]) (![5,2,0,6,1,7,4,3]) (by decide) (by decide)

private theorem rp35287146 : Reached p35287146 := rename (Reached.reflect (Reached.transpose (Reached.reflect (rp54172863)))) (by decide)

private def p35412876 : Perm (Fin 8) := mkPerm (![2,4,3,0,1,7,6,5]) (![3,4,0,2,1,7,6,5]) (by decide) (by decide)

private def p35481276 : Perm (Fin 8) := mkPerm (![2,4,3,7,0,1,6,5]) (![4,5,0,2,1,7,6,3]) (by decide) (by decide)

private def p35487126 : Perm (Fin 8) := mkPerm (![2,4,3,7,6,0,1,5]) (![5,6,0,2,1,7,4,3]) (by decide) (by decide)

private def p35821746 : Perm (Fin 8) := mkPerm (![2,4,7,1,0,6,3,5]) (![4,3,0,6,1,7,5,2]) (by decide) (by decide)

private def p35841276 : Perm (Fin 8) := mkPerm (![2,4,7,3,0,1,6,5]) (![4,5,0,3,1,7,6,2]) (by decide) (by decide)

private def p36152874 : Perm (Fin 8) := mkPerm (![2,5,0,4,1,7,6,3]) (![2,4,0,7,3,1,6,5]) (by decide) (by decide)

private def p36215487 : Perm (Fin 8) := mkPerm (![2,5,1,0,4,3,7,6]) (![3,2,0,5,4,1,7,6]) (by decide) (by decide)

private def p36215847 : Perm (Fin 8) := mkPerm (![2,5,1,0,4,7,3,6]) (![3,2,0,6,4,1,7,5]) (by decide) (by decide)

private def p36215874 : Perm (Fin 8) := mkPerm (![2,5,1,0,4,7,6,3]) (![3,2,0,7,4,1,6,5]) (by decide) (by decide)

private def p43168275 : Perm (Fin 8) := mkPerm (![3,2,0,5,7,1,6,4]) (![2,5,1,0,7,3,6,4]) (by decide) (by decide)

private theorem rp43168275 : Reached p43168275 := .tiles ⟨4,6,7,by decide⟩ ⟨fun x => decide (x=(1,0)),![((1,0),0),((1,0),1),((0,0),0),((1,1),0),((1,2),0),((0,2),0),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p36218475 : Perm (Fin 8) := mkPerm (![2,5,1,0,7,3,6,4]) (![3,2,0,5,7,1,6,4]) (by decide) (by decide)

private theorem rp36218475 : Reached p36218475 := rename (Reached.transpose (rp43168275)) (by decide)

private def p63781254 : Perm (Fin 8) := mkPerm (![5,2,6,7,0,1,4,3]) (![4,5,1,7,6,0,2,3]) (by decide) (by decide)

private theorem rp63781254 : Reached p63781254 := .tiles ⟨0,1,4,by decide⟩ ⟨fun x => decide (x=(4,2)),![((5,0),0),((4,0),0),((5,1),0),((5,1),1),((4,1),0),((4,1),1),((4,2),0),((4,2),1)],by decide,by decide⟩

private def p36218745 : Perm (Fin 8) := mkPerm (![2,5,1,0,7,6,3,4]) (![3,2,0,6,7,1,5,4]) (by decide) (by decide)

private theorem rp36218745 : Reached p36218745 := rename (Reached.reflect (rp63781254)) (by decide)

private def p36251487 : Perm (Fin 8) := mkPerm (![2,5,1,4,0,3,7,6]) (![4,2,0,5,3,1,7,6]) (by decide) (by decide)

private def p36281547 : Perm (Fin 8) := mkPerm (![2,5,1,7,0,4,3,6]) (![4,2,0,6,5,1,7,3]) (by decide) (by decide)

private def p36287145 : Perm (Fin 8) := mkPerm (![2,5,1,7,6,0,3,4]) (![5,2,0,6,7,1,4,3]) (by decide) (by decide)

private theorem rp36287145 : Reached p36287145 := .tiles ⟨0,2,5,by decide⟩ ⟨fun x => decide (x=(5,1)),![((3,1),0),((5,0),0),((4,0),0),((5,1),0),((5,1),1),((4,1),0),((4,2),0),((4,2),1)],by decide,by decide⟩

private def p36412875 : Perm (Fin 8) := mkPerm (![2,5,3,0,1,7,6,4]) (![3,4,0,2,7,1,6,5]) (by decide) (by decide)

private def p36512874 : Perm (Fin 8) := mkPerm (![2,5,4,0,1,7,6,3]) (![3,4,0,7,2,1,6,5]) (by decide) (by decide)

private def p36518274 : Perm (Fin 8) := mkPerm (![2,5,4,0,7,1,6,3]) (![3,5,0,7,2,1,6,4]) (by decide) (by decide)

private theorem rp36518274 : Reached p36518274 := .tiles ⟨4,6,7,by decide⟩ ⟨fun x => decide (x=(1,1)),![((1,0),0),((1,1),0),((1,1),1),((0,1),0),((1,2),0),((0,2),0),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p36581274 : Perm (Fin 8) := mkPerm (![2,5,4,7,0,1,6,3]) (![4,5,0,7,2,1,6,3]) (by decide) (by decide)

private theorem rp36581274 : Reached p36581274 := .tiles ⟨3,6,7,by decide⟩ ⟨fun x => decide (x=(1,1)),![((1,0),0),((1,1),0),((1,1),1),((1,2),0),((0,2),0),((0,2),1),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p36587124 : Perm (Fin 8) := mkPerm (![2,5,4,7,6,0,1,3]) (![5,6,0,7,2,1,4,3]) (by decide) (by decide)

private def p36821745 : Perm (Fin 8) := mkPerm (![2,5,7,1,0,6,3,4]) (![4,3,0,6,7,1,5,2]) (by decide) (by decide)

private def p36827145 : Perm (Fin 8) := mkPerm (![2,5,7,1,6,0,3,4]) (![5,3,0,6,7,1,4,2]) (by decide) (by decide)

private def p36857124 : Perm (Fin 8) := mkPerm (![2,5,7,4,6,0,1,3]) (![5,6,0,7,3,1,4,2]) (by decide) (by decide)

private def p37216485 : Perm (Fin 8) := mkPerm (![2,6,1,0,5,3,7,4]) (![3,2,0,5,7,4,1,6]) (by decide) (by decide)

private def p37216845 : Perm (Fin 8) := mkPerm (![2,6,1,0,5,7,3,4]) (![3,2,0,6,7,4,1,5]) (by decide) (by decide)

private theorem rp37216845 : Reached p37216845 := .tiles ⟨1,4,6,by decide⟩ ⟨fun x => decide (x=(2,2)),![((3,0),0),((3,1),0),((2,2),0),((2,2),1),((4,0),0),((5,1),0),((4,1),0),((4,1),1)],by decide,by decide⟩

private def p37218564 : Perm (Fin 8) := mkPerm (![2,6,1,0,7,4,5,3]) (![3,2,0,7,5,6,1,4]) (by decide) (by decide)

private theorem rp37218564 : Reached p37218564 := .tiles ⟨1,5,7,by decide⟩ ⟨fun x => decide (x=(0,2)),![((1,0),0),((1,2),0),((0,2),0),((0,2),1),((3,0),0),((2,1),0),((2,1),1),((2,0),0)],by decide,by decide⟩

private def p37218645 : Perm (Fin 8) := mkPerm (![2,6,1,0,7,5,3,4]) (![3,2,0,6,7,5,1,4]) (by decide) (by decide)

private theorem rp37218645 : Reached p37218645 := .tiles ⟨1,5,6,by decide⟩ ⟨fun x => decide (x=(0,2)),![((1,0),0),((1,2),0),((0,2),0),((0,2),1),((3,0),0),((2,1),0),((2,0),0),((2,0),1)],by decide,by decide⟩

private def p37412865 : Perm (Fin 8) := mkPerm (![2,6,3,0,1,7,5,4]) (![3,4,0,2,7,6,1,5]) (by decide) (by decide)

private def p37586124 : Perm (Fin 8) := mkPerm (![2,6,4,7,5,0,1,3]) (![5,6,0,7,2,4,1,3]) (by decide) (by decide)

private def p37815624 : Perm (Fin 8) := mkPerm (![2,6,7,0,4,5,1,3]) (![3,6,0,7,4,5,1,2]) (by decide) (by decide)

private def p37821465 : Perm (Fin 8) := mkPerm (![2,6,7,1,0,3,5,4]) (![4,3,0,5,7,6,1,2]) (by decide) (by decide)

private def p37821546 : Perm (Fin 8) := mkPerm (![2,6,7,1,0,4,3,5]) (![4,3,0,6,5,7,1,2]) (by decide) (by decide)

private def p37821564 : Perm (Fin 8) := mkPerm (![2,6,7,1,0,4,5,3]) (![4,3,0,7,5,6,1,2]) (by decide) (by decide)

private def p37821645 : Perm (Fin 8) := mkPerm (![2,6,7,1,0,5,3,4]) (![4,3,0,6,7,5,1,2]) (by decide) (by decide)

private def p37824165 : Perm (Fin 8) := mkPerm (![2,6,7,1,3,0,5,4]) (![5,3,0,4,7,6,1,2]) (by decide) (by decide)

private def p37841265 : Perm (Fin 8) := mkPerm (![2,6,7,3,0,1,5,4]) (![4,5,0,3,7,6,1,2]) (by decide) (by decide)

private def p37846125 : Perm (Fin 8) := mkPerm (![2,6,7,3,5,0,1,4]) (![5,6,0,3,7,4,1,2]) (by decide) (by decide)

private def p37856124 : Perm (Fin 8) := mkPerm (![2,6,7,4,5,0,1,3]) (![5,6,0,7,3,4,1,2]) (by decide) (by decide)

private def p38215476 : Perm (Fin 8) := mkPerm (![2,7,1,0,4,3,6,5]) (![3,2,0,5,4,7,6,1]) (by decide) (by decide)

private def p38215746 : Perm (Fin 8) := mkPerm (![2,7,1,0,4,6,3,5]) (![3,2,0,6,4,7,5,1]) (by decide) (by decide)

private def p38216475 : Perm (Fin 8) := mkPerm (![2,7,1,0,5,3,6,4]) (![3,2,0,5,7,4,6,1]) (by decide) (by decide)

private def p38216745 : Perm (Fin 8) := mkPerm (![2,7,1,0,5,6,3,4]) (![3,2,0,6,7,4,5,1]) (by decide) (by decide)

private def p41532876 : Perm (Fin 8) := mkPerm (![3,0,4,2,1,7,6,5]) (![1,4,3,0,2,7,6,5]) (by decide) (by decide)

private def p41538276 : Perm (Fin 8) := mkPerm (![3,0,4,2,7,1,6,5]) (![1,5,3,0,2,7,6,4]) (by decide) (by decide)

private def p41538726 : Perm (Fin 8) := mkPerm (![3,0,4,2,7,6,1,5]) (![1,6,3,0,2,7,5,4]) (by decide) (by decide)

private def p41658723 : Perm (Fin 8) := mkPerm (![3,0,5,4,7,6,1,2]) (![1,6,7,0,3,2,5,4]) (by decide) (by decide)

private def p41685723 : Perm (Fin 8) := mkPerm (![3,0,5,7,4,6,1,2]) (![1,6,7,0,4,2,5,3]) (by decide) (by decide)

private def p41758623 : Perm (Fin 8) := mkPerm (![3,0,6,4,7,5,1,2]) (![1,6,7,0,3,5,2,4]) (by decide) (by decide)

private def p41783265 : Perm (Fin 8) := mkPerm (![3,0,6,7,2,1,5,4]) (![1,5,4,0,7,6,2,3]) (by decide) (by decide)

private def p41785623 : Perm (Fin 8) := mkPerm (![3,0,6,7,4,5,1,2]) (![1,6,7,0,4,5,2,3]) (by decide) (by decide)

private def p42153876 : Perm (Fin 8) := mkPerm (![3,1,0,4,2,7,6,5]) (![2,1,4,0,3,7,6,5]) (by decide) (by decide)

private def p42165873 : Perm (Fin 8) := mkPerm (![3,1,0,5,4,7,6,2]) (![2,1,7,0,4,3,6,5]) (by decide) (by decide)

private def p42168573 : Perm (Fin 8) := mkPerm (![3,1,0,5,7,4,6,2]) (![2,1,7,0,5,3,6,4]) (by decide) (by decide)

private def p42175386 : Perm (Fin 8) := mkPerm (![3,1,0,6,4,2,7,5]) (![2,1,5,0,4,7,3,6]) (by decide) (by decide)

private def p42175863 : Perm (Fin 8) := mkPerm (![3,1,0,6,4,7,5,2]) (![2,1,7,0,4,6,3,5]) (by decide) (by decide)

private def p42178536 : Perm (Fin 8) := mkPerm (![3,1,0,6,7,4,2,5]) (![2,1,6,0,5,7,3,4]) (by decide) (by decide)

private def p42178563 : Perm (Fin 8) := mkPerm (![3,1,0,6,7,4,5,2]) (![2,1,7,0,5,6,3,4]) (by decide) (by decide)

private def p42178635 : Perm (Fin 8) := mkPerm (![3,1,0,6,7,5,2,4]) (![2,1,6,0,7,5,3,4]) (by decide) (by decide)

private def p42185376 : Perm (Fin 8) := mkPerm (![3,1,0,7,4,2,6,5]) (![2,1,5,0,4,7,6,3]) (by decide) (by decide)

private def p42186735 : Perm (Fin 8) := mkPerm (![3,1,0,7,5,6,2,4]) (![2,1,6,0,7,4,5,3]) (by decide) (by decide)

private def p42513876 : Perm (Fin 8) := mkPerm (![3,1,4,0,2,7,6,5]) (![3,1,4,0,2,7,6,5]) (by decide) (by decide)

private def p42518376 : Perm (Fin 8) := mkPerm (![3,1,4,0,7,2,6,5]) (![3,1,5,0,2,7,6,4]) (by decide) (by decide)

private def p42518736 : Perm (Fin 8) := mkPerm (![3,1,4,0,7,6,2,5]) (![3,1,6,0,2,7,5,4]) (by decide) (by decide)

private def p42531876 : Perm (Fin 8) := mkPerm (![3,1,4,2,0,7,6,5]) (![4,1,3,0,2,7,6,5]) (by decide) (by decide)

private def p42538176 : Perm (Fin 8) := mkPerm (![3,1,4,2,7,0,6,5]) (![5,1,3,0,2,7,6,4]) (by decide) (by decide)

private def p42538716 : Perm (Fin 8) := mkPerm (![3,1,4,2,7,6,0,5]) (![6,1,3,0,2,7,5,4]) (by decide) (by decide)

private def p42613875 : Perm (Fin 8) := mkPerm (![3,1,5,0,2,7,6,4]) (![3,1,4,0,7,2,6,5]) (by decide) (by decide)

private def p43618275 : Perm (Fin 8) := mkPerm (![3,2,5,0,7,1,6,4]) (![3,5,1,0,7,2,6,4]) (by decide) (by decide)

private theorem rp43618275 : Reached p43618275 := .tiles ⟨4,6,7,by decide⟩ ⟨fun x => decide (x=(1,0)),![((1,0),0),((1,0),1),((1,1),0),((0,1),0),((1,2),0),((0,2),0),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p42618735 : Perm (Fin 8) := mkPerm (![3,1,5,0,7,6,2,4]) (![3,1,6,0,7,2,5,4]) (by decide) (by decide)

private theorem rp42618735 : Reached p42618735 := rename (Reached.reflect (Reached.transpose (Reached.reflect (rp43618275)))) (by decide)

private def p42651387 : Perm (Fin 8) := mkPerm (![3,1,5,4,0,2,7,6]) (![4,1,5,0,3,2,7,6]) (by decide) (by decide)

private def p42651837 : Perm (Fin 8) := mkPerm (![3,1,5,4,0,7,2,6]) (![4,1,6,0,3,2,7,5]) (by decide) (by decide)

private def p42651873 : Perm (Fin 8) := mkPerm (![3,1,5,4,0,7,6,2]) (![4,1,7,0,3,2,6,5]) (by decide) (by decide)

private def p42658713 : Perm (Fin 8) := mkPerm (![3,1,5,4,7,6,0,2]) (![6,1,7,0,3,2,5,4]) (by decide) (by decide)

private def p42685713 : Perm (Fin 8) := mkPerm (![3,1,5,7,4,6,0,2]) (![6,1,7,0,4,2,5,3]) (by decide) (by decide)

private def p42713865 : Perm (Fin 8) := mkPerm (![3,1,6,0,2,7,5,4]) (![3,1,4,0,7,6,2,5]) (by decide) (by decide)

private def p42718365 : Perm (Fin 8) := mkPerm (![3,1,6,0,7,2,5,4]) (![3,1,5,0,7,6,2,4]) (by decide) (by decide)

private def p42758613 : Perm (Fin 8) := mkPerm (![3,1,6,4,7,5,0,2]) (![6,1,7,0,3,5,2,4]) (by decide) (by decide)

private def p42761385 : Perm (Fin 8) := mkPerm (![3,1,6,5,0,2,7,4]) (![4,1,5,0,7,3,2,6]) (by decide) (by decide)

private def p42761835 : Perm (Fin 8) := mkPerm (![3,1,6,5,0,7,2,4]) (![4,1,6,0,7,3,2,5]) (by decide) (by decide)

private def p57218634 : Perm (Fin 8) := mkPerm (![4,6,1,0,7,5,2,3]) (![3,2,6,7,0,5,1,4]) (by decide) (by decide)

private theorem rp57218634 : Reached p57218634 := .tiles ⟨1,5,6,by decide⟩ ⟨fun x => decide (x=(0,2)),![((1,1),0),((1,2),0),((0,2),0),((0,2),1),((3,0),0),((2,1),0),((2,0),0),((2,0),1)],by decide,by decide⟩

private def p42781365 : Perm (Fin 8) := mkPerm (![3,1,6,7,0,2,5,4]) (![4,1,5,0,7,6,2,3]) (by decide) (by decide)

private theorem rp42781365 : Reached p42781365 := rename (Reached.reflect (rp57218634)) (by decide)

private def p42785613 : Perm (Fin 8) := mkPerm (![3,1,6,7,4,5,0,2]) (![6,1,7,0,4,5,2,3]) (by decide) (by decide)

private def p43152876 : Perm (Fin 8) := mkPerm (![3,2,0,4,1,7,6,5]) (![2,4,1,0,3,7,6,5]) (by decide) (by decide)

private def p43162875 : Perm (Fin 8) := mkPerm (![3,2,0,5,1,7,6,4]) (![2,4,1,0,7,3,6,5]) (by decide) (by decide)

private def p43165287 : Perm (Fin 8) := mkPerm (![3,2,0,5,4,1,7,6]) (![2,5,1,0,4,3,7,6]) (by decide) (by decide)

private def p43165872 : Perm (Fin 8) := mkPerm (![3,2,0,5,4,7,6,1]) (![2,7,1,0,4,3,6,5]) (by decide) (by decide)

private def p43168572 : Perm (Fin 8) := mkPerm (![3,2,0,5,7,4,6,1]) (![2,7,1,0,5,3,6,4]) (by decide) (by decide)

private def p43175286 : Perm (Fin 8) := mkPerm (![3,2,0,6,4,1,7,5]) (![2,5,1,0,4,7,3,6]) (by decide) (by decide)

private def p43175862 : Perm (Fin 8) := mkPerm (![3,2,0,6,4,7,5,1]) (![2,7,1,0,4,6,3,5]) (by decide) (by decide)

private def p43178265 : Perm (Fin 8) := mkPerm (![3,2,0,6,7,1,5,4]) (![2,5,1,0,7,6,3,4]) (by decide) (by decide)

private def p43178526 : Perm (Fin 8) := mkPerm (![3,2,0,6,7,4,1,5]) (![2,6,1,0,5,7,3,4]) (by decide) (by decide)

private def p43178562 : Perm (Fin 8) := mkPerm (![3,2,0,6,7,4,5,1]) (![2,7,1,0,5,6,3,4]) (by decide) (by decide)

private def p43178625 : Perm (Fin 8) := mkPerm (![3,2,0,6,7,5,1,4]) (![2,6,1,0,7,5,3,4]) (by decide) (by decide)

private def p43185276 : Perm (Fin 8) := mkPerm (![3,2,0,7,4,1,6,5]) (![2,5,1,0,4,7,6,3]) (by decide) (by decide)

private def p43186725 : Perm (Fin 8) := mkPerm (![3,2,0,7,5,6,1,4]) (![2,6,1,0,7,4,5,3]) (by decide) (by decide)

private def p43512876 : Perm (Fin 8) := mkPerm (![3,2,4,0,1,7,6,5]) (![3,4,1,0,2,7,6,5]) (by decide) (by decide)

private def p43581276 : Perm (Fin 8) := mkPerm (![3,2,4,7,0,1,6,5]) (![4,5,1,0,2,7,6,3]) (by decide) (by decide)

private def p43587126 : Perm (Fin 8) := mkPerm (![3,2,4,7,6,0,1,5]) (![5,6,1,0,2,7,4,3]) (by decide) (by decide)

private def p43612875 : Perm (Fin 8) := mkPerm (![3,2,5,0,1,7,6,4]) (![3,4,1,0,7,2,6,5]) (by decide) (by decide)

private def p43615287 : Perm (Fin 8) := mkPerm (![3,2,5,0,4,1,7,6]) (![3,5,1,0,4,2,7,6]) (by decide) (by decide)

private def p43618527 : Perm (Fin 8) := mkPerm (![3,2,5,0,7,4,1,6]) (![3,6,1,0,5,2,7,4]) (by decide) (by decide)

private def p43651287 : Perm (Fin 8) := mkPerm (![3,2,5,4,0,1,7,6]) (![4,5,1,0,3,2,7,6]) (by decide) (by decide)

private def p43651827 : Perm (Fin 8) := mkPerm (![3,2,5,4,0,7,1,6]) (![4,6,1,0,3,2,7,5]) (by decide) (by decide)

private def p43651872 : Perm (Fin 8) := mkPerm (![3,2,5,4,0,7,6,1]) (![4,7,1,0,3,2,6,5]) (by decide) (by decide)

private def p43658127 : Perm (Fin 8) := mkPerm (![3,2,5,4,7,0,1,6]) (![5,6,1,0,3,2,7,4]) (by decide) (by decide)

private def p43658172 : Perm (Fin 8) := mkPerm (![3,2,5,4,7,0,6,1]) (![5,7,1,0,3,2,6,4]) (by decide) (by decide)

private def p43658712 : Perm (Fin 8) := mkPerm (![3,2,5,4,7,6,0,1]) (![6,7,1,0,3,2,5,4]) (by decide) (by decide)

private def p43681275 : Perm (Fin 8) := mkPerm (![3,2,5,7,0,1,6,4]) (![4,5,1,0,7,2,6,3]) (by decide) (by decide)

private def p43685127 : Perm (Fin 8) := mkPerm (![3,2,5,7,4,0,1,6]) (![5,6,1,0,4,2,7,3]) (by decide) (by decide)

private def p43685712 : Perm (Fin 8) := mkPerm (![3,2,5,7,4,6,0,1]) (![6,7,1,0,4,2,5,3]) (by decide) (by decide)

private def p43687125 : Perm (Fin 8) := mkPerm (![3,2,5,7,6,0,1,4]) (![5,6,1,0,7,2,4,3]) (by decide) (by decide)

private def p43712865 : Perm (Fin 8) := mkPerm (![3,2,6,0,1,7,5,4]) (![3,4,1,0,7,6,2,5]) (by decide) (by decide)

private def p43716285 : Perm (Fin 8) := mkPerm (![3,2,6,0,5,1,7,4]) (![3,5,1,0,7,4,2,6]) (by decide) (by decide)

private def p43718562 : Perm (Fin 8) := mkPerm (![3,2,6,0,7,4,5,1]) (![3,7,1,0,5,6,2,4]) (by decide) (by decide)

private def p43751286 : Perm (Fin 8) := mkPerm (![3,2,6,4,0,1,7,5]) (![4,5,1,0,3,7,2,6]) (by decide) (by decide)

private def p43758612 : Perm (Fin 8) := mkPerm (![3,2,6,4,7,5,0,1]) (![6,7,1,0,3,5,2,4]) (by decide) (by decide)

private def p43761285 : Perm (Fin 8) := mkPerm (![3,2,6,5,0,1,7,4]) (![4,5,1,0,7,3,2,6]) (by decide) (by decide)

private def p43768125 : Perm (Fin 8) := mkPerm (![3,2,6,5,7,0,1,4]) (![5,6,1,0,7,3,2,4]) (by decide) (by decide)

private def p43781562 : Perm (Fin 8) := mkPerm (![3,2,6,7,0,4,5,1]) (![4,7,1,0,5,6,2,3]) (by decide) (by decide)

private def p43781625 : Perm (Fin 8) := mkPerm (![3,2,6,7,0,5,1,4]) (![4,6,1,0,7,5,2,3]) (by decide) (by decide)

private def p43785126 : Perm (Fin 8) := mkPerm (![3,2,6,7,4,0,1,5]) (![5,6,1,0,4,7,2,3]) (by decide) (by decide)

private def p43785162 : Perm (Fin 8) := mkPerm (![3,2,6,7,4,0,5,1]) (![5,7,1,0,4,6,2,3]) (by decide) (by decide)

private def p43785612 : Perm (Fin 8) := mkPerm (![3,2,6,7,4,5,0,1]) (![6,7,1,0,4,5,2,3]) (by decide) (by decide)

private def p43786125 : Perm (Fin 8) := mkPerm (![3,2,6,7,5,0,1,4]) (![5,6,1,0,7,4,2,3]) (by decide) (by decide)

private def p43816725 : Perm (Fin 8) := mkPerm (![3,2,7,0,5,6,1,4]) (![3,6,1,0,7,4,5,2]) (by decide) (by decide)

private def p43851276 : Perm (Fin 8) := mkPerm (![3,2,7,4,0,1,6,5]) (![4,5,1,0,3,7,6,2]) (by decide) (by decide)

private def p43857126 : Perm (Fin 8) := mkPerm (![3,2,7,4,6,0,1,5]) (![5,6,1,0,3,7,4,2]) (by decide) (by decide)

private def p43867125 : Perm (Fin 8) := mkPerm (![3,2,7,5,6,0,1,4]) (![5,6,1,0,7,3,4,2]) (by decide) (by decide)

private def p45132876 : Perm (Fin 8) := mkPerm (![3,4,0,2,1,7,6,5]) (![2,4,3,0,1,7,6,5]) (by decide) (by decide)

private def p45138276 : Perm (Fin 8) := mkPerm (![3,4,0,2,7,1,6,5]) (![2,5,3,0,1,7,6,4]) (by decide) (by decide)

private def p45138726 : Perm (Fin 8) := mkPerm (![3,4,0,2,7,6,1,5]) (![2,6,3,0,1,7,5,4]) (by decide) (by decide)

private def p45183276 : Perm (Fin 8) := mkPerm (![3,4,0,7,2,1,6,5]) (![2,5,4,0,1,7,6,3]) (by decide) (by decide)

private def p45213876 : Perm (Fin 8) := mkPerm (![3,4,1,0,2,7,6,5]) (![3,2,4,0,1,7,6,5]) (by decide) (by decide)

private def p45218376 : Perm (Fin 8) := mkPerm (![3,4,1,0,7,2,6,5]) (![3,2,5,0,1,7,6,4]) (by decide) (by decide)

private def p45218736 : Perm (Fin 8) := mkPerm (![3,4,1,0,7,6,2,5]) (![3,2,6,0,1,7,5,4]) (by decide) (by decide)

private def p45231876 : Perm (Fin 8) := mkPerm (![3,4,1,2,0,7,6,5]) (![4,2,3,0,1,7,6,5]) (by decide) (by decide)

private def p45238176 : Perm (Fin 8) := mkPerm (![3,4,1,2,7,0,6,5]) (![5,2,3,0,1,7,6,4]) (by decide) (by decide)

private def p45238716 : Perm (Fin 8) := mkPerm (![3,4,1,2,7,6,0,5]) (![6,2,3,0,1,7,5,4]) (by decide) (by decide)

private def p45281376 : Perm (Fin 8) := mkPerm (![3,4,1,7,0,2,6,5]) (![4,2,5,0,1,7,6,3]) (by decide) (by decide)

private def p45287136 : Perm (Fin 8) := mkPerm (![3,4,1,7,6,0,2,5]) (![5,2,6,0,1,7,4,3]) (by decide) (by decide)

private def p45312876 : Perm (Fin 8) := mkPerm (![3,4,2,0,1,7,6,5]) (![3,4,2,0,1,7,6,5]) (by decide) (by decide)

private def p45318276 : Perm (Fin 8) := mkPerm (![3,4,2,0,7,1,6,5]) (![3,5,2,0,1,7,6,4]) (by decide) (by decide)

private def p45318726 : Perm (Fin 8) := mkPerm (![3,4,2,0,7,6,1,5]) (![3,6,2,0,1,7,5,4]) (by decide) (by decide)

private def p45381276 : Perm (Fin 8) := mkPerm (![3,4,2,7,0,1,6,5]) (![4,5,2,0,1,7,6,3]) (by decide) (by decide)

private def p45387126 : Perm (Fin 8) := mkPerm (![3,4,2,7,6,0,1,5]) (![5,6,2,0,1,7,4,3]) (by decide) (by decide)

private def p45813276 : Perm (Fin 8) := mkPerm (![3,4,7,0,2,1,6,5]) (![3,5,4,0,1,7,6,2]) (by decide) (by decide)

private def p45821376 : Perm (Fin 8) := mkPerm (![3,4,7,1,0,2,6,5]) (![4,3,5,0,1,7,6,2]) (by decide) (by decide)

private def p45821736 : Perm (Fin 8) := mkPerm (![3,4,7,1,0,6,2,5]) (![4,3,6,0,1,7,5,2]) (by decide) (by decide)

private def p45823176 : Perm (Fin 8) := mkPerm (![3,4,7,1,2,0,6,5]) (![5,3,4,0,1,7,6,2]) (by decide) (by decide)

private def p45827136 : Perm (Fin 8) := mkPerm (![3,4,7,1,6,0,2,5]) (![5,3,6,0,1,7,4,2]) (by decide) (by decide)

private def p45831276 : Perm (Fin 8) := mkPerm (![3,4,7,2,0,1,6,5]) (![4,5,3,0,1,7,6,2]) (by decide) (by decide)

private def p46183275 : Perm (Fin 8) := mkPerm (![3,5,0,7,2,1,6,4]) (![2,5,4,0,7,1,6,3]) (by decide) (by decide)

private def p46215387 : Perm (Fin 8) := mkPerm (![3,5,1,0,4,2,7,6]) (![3,2,5,0,4,1,7,6]) (by decide) (by decide)

private def p46218375 : Perm (Fin 8) := mkPerm (![3,5,1,0,7,2,6,4]) (![3,2,5,0,7,1,6,4]) (by decide) (by decide)

private def p46218537 : Perm (Fin 8) := mkPerm (![3,5,1,0,7,4,2,6]) (![3,2,6,0,5,1,7,4]) (by decide) (by decide)

private def p46231875 : Perm (Fin 8) := mkPerm (![3,5,1,2,0,7,6,4]) (![4,2,3,0,7,1,6,5]) (by decide) (by decide)

private def p46238715 : Perm (Fin 8) := mkPerm (![3,5,1,2,7,6,0,4]) (![6,2,3,0,7,1,5,4]) (by decide) (by decide)

private def p46312875 : Perm (Fin 8) := mkPerm (![3,5,2,0,1,7,6,4]) (![3,4,2,0,7,1,6,5]) (by decide) (by decide)

private def p46351287 : Perm (Fin 8) := mkPerm (![3,5,2,4,0,1,7,6]) (![4,5,2,0,3,1,7,6]) (by decide) (by decide)

private def p46351827 : Perm (Fin 8) := mkPerm (![3,5,2,4,0,7,1,6]) (![4,6,2,0,3,1,7,5]) (by decide) (by decide)

private def p46351872 : Perm (Fin 8) := mkPerm (![3,5,2,4,0,7,6,1]) (![4,7,2,0,3,1,6,5]) (by decide) (by decide)

private def p46358127 : Perm (Fin 8) := mkPerm (![3,5,2,4,7,0,1,6]) (![5,6,2,0,3,1,7,4]) (by decide) (by decide)

private def p46358172 : Perm (Fin 8) := mkPerm (![3,5,2,4,7,0,6,1]) (![5,7,2,0,3,1,6,4]) (by decide) (by decide)

private def p46358712 : Perm (Fin 8) := mkPerm (![3,5,2,4,7,6,0,1]) (![6,7,2,0,3,1,5,4]) (by decide) (by decide)

private def p46387125 : Perm (Fin 8) := mkPerm (![3,5,2,7,6,0,1,4]) (![5,6,2,0,7,1,4,3]) (by decide) (by decide)

private def p46512873 : Perm (Fin 8) := mkPerm (![3,5,4,0,1,7,6,2]) (![3,4,7,0,2,1,6,5]) (by decide) (by decide)

private def p46518723 : Perm (Fin 8) := mkPerm (![3,5,4,0,7,6,1,2]) (![3,6,7,0,2,1,5,4]) (by decide) (by decide)

private def p46581273 : Perm (Fin 8) := mkPerm (![3,5,4,7,0,1,6,2]) (![4,5,7,0,2,1,6,3]) (by decide) (by decide)

private def p46581723 : Perm (Fin 8) := mkPerm (![3,5,4,7,0,6,1,2]) (![4,6,7,0,2,1,5,3]) (by decide) (by decide)

private def p46587123 : Perm (Fin 8) := mkPerm (![3,5,4,7,6,0,1,2]) (![5,6,7,0,2,1,4,3]) (by decide) (by decide)

private def p46823715 : Perm (Fin 8) := mkPerm (![3,5,7,1,2,6,0,4]) (![6,3,4,0,7,1,5,2]) (by decide) (by decide)

private def p46835712 : Perm (Fin 8) := mkPerm (![3,5,7,2,4,6,0,1]) (![6,7,3,0,4,1,5,2]) (by decide) (by decide)

private def p46837125 : Perm (Fin 8) := mkPerm (![3,5,7,2,6,0,1,4]) (![5,6,3,0,7,1,4,2]) (by decide) (by decide)

private def p46857123 : Perm (Fin 8) := mkPerm (![3,5,7,4,6,0,1,2]) (![5,6,7,0,3,1,4,2]) (by decide) (by decide)

private def p47185623 : Perm (Fin 8) := mkPerm (![3,6,0,7,4,5,1,2]) (![2,6,7,0,4,5,1,3]) (by decide) (by decide)

private def p47216385 : Perm (Fin 8) := mkPerm (![3,6,1,0,5,2,7,4]) (![3,2,5,0,7,4,1,6]) (by decide) (by decide)

private def p47218563 : Perm (Fin 8) := mkPerm (![3,6,1,0,7,4,5,2]) (![3,2,7,0,5,6,1,4]) (by decide) (by decide)

private def p47231865 : Perm (Fin 8) := mkPerm (![3,6,1,2,0,7,5,4]) (![4,2,3,0,7,6,1,5]) (by decide) (by decide)

private def p47238165 : Perm (Fin 8) := mkPerm (![3,6,1,2,7,0,5,4]) (![5,2,3,0,7,6,1,4]) (by decide) (by decide)

private def p47281563 : Perm (Fin 8) := mkPerm (![3,6,1,7,0,4,5,2]) (![4,2,7,0,5,6,1,3]) (by decide) (by decide)

private def p47285613 : Perm (Fin 8) := mkPerm (![3,6,1,7,4,5,0,2]) (![6,2,7,0,4,5,1,3]) (by decide) (by decide)

private def p47312865 : Perm (Fin 8) := mkPerm (![3,6,2,0,1,7,5,4]) (![3,4,2,0,7,6,1,5]) (by decide) (by decide)

private def p47381265 : Perm (Fin 8) := mkPerm (![3,6,2,7,0,1,5,4]) (![4,5,2,0,7,6,1,3]) (by decide) (by decide)

private def p47381562 : Perm (Fin 8) := mkPerm (![3,6,2,7,0,4,5,1]) (![4,7,2,0,5,6,1,3]) (by decide) (by decide)

private def p47385612 : Perm (Fin 8) := mkPerm (![3,6,2,7,4,5,0,1]) (![6,7,2,0,4,5,1,3]) (by decide) (by decide)

private def p47586123 : Perm (Fin 8) := mkPerm (![3,6,4,7,5,0,1,2]) (![5,6,7,0,2,4,1,3]) (by decide) (by decide)

private def p47813265 : Perm (Fin 8) := mkPerm (![3,6,7,0,2,1,5,4]) (![3,5,4,0,7,6,1,2]) (by decide) (by decide)

private def p47815623 : Perm (Fin 8) := mkPerm (![3,6,7,0,4,5,1,2]) (![3,6,7,0,4,5,1,2]) (by decide) (by decide)

private def p47821365 : Perm (Fin 8) := mkPerm (![3,6,7,1,0,2,5,4]) (![4,3,5,0,7,6,1,2]) (by decide) (by decide)

private def p47821563 : Perm (Fin 8) := mkPerm (![3,6,7,1,0,4,5,2]) (![4,3,7,0,5,6,1,2]) (by decide) (by decide)

private def p47821635 : Perm (Fin 8) := mkPerm (![3,6,7,1,0,5,2,4]) (![4,3,6,0,7,5,1,2]) (by decide) (by decide)

private def p47823165 : Perm (Fin 8) := mkPerm (![3,6,7,1,2,0,5,4]) (![5,3,4,0,7,6,1,2]) (by decide) (by decide)

private def p47825163 : Perm (Fin 8) := mkPerm (![3,6,7,1,4,0,5,2]) (![5,3,7,0,4,6,1,2]) (by decide) (by decide)

private def p47826135 : Perm (Fin 8) := mkPerm (![3,6,7,1,5,0,2,4]) (![5,3,6,0,7,4,1,2]) (by decide) (by decide)

private def p47831265 : Perm (Fin 8) := mkPerm (![3,6,7,2,0,1,5,4]) (![4,5,3,0,7,6,1,2]) (by decide) (by decide)

private def p47835126 : Perm (Fin 8) := mkPerm (![3,6,7,2,4,0,1,5]) (![5,6,3,0,4,7,1,2]) (by decide) (by decide)

private def p47835162 : Perm (Fin 8) := mkPerm (![3,6,7,2,4,0,5,1]) (![5,7,3,0,4,6,1,2]) (by decide) (by decide)

private def p47835612 : Perm (Fin 8) := mkPerm (![3,6,7,2,4,5,0,1]) (![6,7,3,0,4,5,1,2]) (by decide) (by decide)

private def p47851263 : Perm (Fin 8) := mkPerm (![3,6,7,4,0,1,5,2]) (![4,5,7,0,3,6,1,2]) (by decide) (by decide)

private def p47851623 : Perm (Fin 8) := mkPerm (![3,6,7,4,0,5,1,2]) (![4,6,7,0,3,5,1,2]) (by decide) (by decide)

private def p47856123 : Perm (Fin 8) := mkPerm (![3,6,7,4,5,0,1,2]) (![5,6,7,0,3,4,1,2]) (by decide) (by decide)

private def p48216735 : Perm (Fin 8) := mkPerm (![3,7,1,0,5,6,2,4]) (![3,2,6,0,7,4,5,1]) (by decide) (by decide)

private def p48267135 : Perm (Fin 8) := mkPerm (![3,7,1,5,6,0,2,4]) (![5,2,6,0,7,3,4,1]) (by decide) (by decide)

private def p48351276 : Perm (Fin 8) := mkPerm (![3,7,2,4,0,1,6,5]) (![4,5,2,0,3,7,6,1]) (by decide) (by decide)

private def p51783264 : Perm (Fin 8) := mkPerm (![4,0,6,7,2,1,5,3]) (![1,5,4,7,0,6,2,3]) (by decide) (by decide)

private def p52143876 : Perm (Fin 8) := mkPerm (![4,1,0,3,2,7,6,5]) (![2,1,4,3,0,7,6,5]) (by decide) (by decide)

private def p52148376 : Perm (Fin 8) := mkPerm (![4,1,0,3,7,2,6,5]) (![2,1,5,3,0,7,6,4]) (by decide) (by decide)

private def p52148736 : Perm (Fin 8) := mkPerm (![4,1,0,3,7,6,2,5]) (![2,1,6,3,0,7,5,4]) (by decide) (by decide)

private def p52164387 : Perm (Fin 8) := mkPerm (![4,1,0,5,3,2,7,6]) (![2,1,5,4,0,3,7,6]) (by decide) (by decide)

private def p52164837 : Perm (Fin 8) := mkPerm (![4,1,0,5,3,7,2,6]) (![2,1,6,4,0,3,7,5]) (by decide) (by decide)

private def p52164873 : Perm (Fin 8) := mkPerm (![4,1,0,5,3,7,6,2]) (![2,1,7,4,0,3,6,5]) (by decide) (by decide)

private def p52168734 : Perm (Fin 8) := mkPerm (![4,1,0,5,7,6,2,3]) (![2,1,6,7,0,3,5,4]) (by decide) (by decide)

private def p52176834 : Perm (Fin 8) := mkPerm (![4,1,0,6,5,7,2,3]) (![2,1,6,7,0,4,3,5]) (by decide) (by decide)

private def p52178364 : Perm (Fin 8) := mkPerm (![4,1,0,6,7,2,5,3]) (![2,1,5,7,0,6,3,4]) (by decide) (by decide)

private def p52178436 : Perm (Fin 8) := mkPerm (![4,1,0,6,7,3,2,5]) (![2,1,6,5,0,7,3,4]) (by decide) (by decide)

private def p52178634 : Perm (Fin 8) := mkPerm (![4,1,0,6,7,5,2,3]) (![2,1,6,7,0,5,3,4]) (by decide) (by decide)

private def p52184376 : Perm (Fin 8) := mkPerm (![4,1,0,7,3,2,6,5]) (![2,1,5,4,0,7,6,3]) (by decide) (by decide)

private def p52186734 : Perm (Fin 8) := mkPerm (![4,1,0,7,5,6,2,3]) (![2,1,6,7,0,4,5,3]) (by decide) (by decide)

private def p52413876 : Perm (Fin 8) := mkPerm (![4,1,3,0,2,7,6,5]) (![3,1,4,2,0,7,6,5]) (by decide) (by decide)

private def p52614387 : Perm (Fin 8) := mkPerm (![4,1,5,0,3,2,7,6]) (![3,1,5,4,0,2,7,6]) (by decide) (by decide)

private def p52618437 : Perm (Fin 8) := mkPerm (![4,1,5,0,7,3,2,6]) (![3,1,6,5,0,2,7,4]) (by decide) (by decide)

private def p52618734 : Perm (Fin 8) := mkPerm (![4,1,5,0,7,6,2,3]) (![3,1,6,7,0,2,5,4]) (by decide) (by decide)

private def p52687134 : Perm (Fin 8) := mkPerm (![4,1,5,7,6,0,2,3]) (![5,1,6,7,0,2,4,3]) (by decide) (by decide)

private def p52714386 : Perm (Fin 8) := mkPerm (![4,1,6,0,3,2,7,5]) (![3,1,5,4,0,7,2,6]) (by decide) (by decide)

private def p52718436 : Perm (Fin 8) := mkPerm (![4,1,6,0,7,3,2,5]) (![3,1,6,5,0,7,2,4]) (by decide) (by decide)

private def p52761834 : Perm (Fin 8) := mkPerm (![4,1,6,5,0,7,2,3]) (![4,1,6,7,0,3,2,5]) (by decide) (by decide)

private def p52768134 : Perm (Fin 8) := mkPerm (![4,1,6,5,7,0,2,3]) (![5,1,6,7,0,3,2,4]) (by decide) (by decide)

private def p52781436 : Perm (Fin 8) := mkPerm (![4,1,6,7,0,3,2,5]) (![4,1,6,5,0,7,2,3]) (by decide) (by decide)

private def p52783614 : Perm (Fin 8) := mkPerm (![4,1,6,7,2,5,0,3]) (![6,1,4,7,0,5,2,3]) (by decide) (by decide)

private def p52814376 : Perm (Fin 8) := mkPerm (![4,1,7,0,3,2,6,5]) (![3,1,5,4,0,7,6,2]) (by decide) (by decide)

private def p53142876 : Perm (Fin 8) := mkPerm (![4,2,0,3,1,7,6,5]) (![2,4,1,3,0,7,6,5]) (by decide) (by decide)

private def p53162874 : Perm (Fin 8) := mkPerm (![4,2,0,5,1,7,6,3]) (![2,4,1,7,0,3,6,5]) (by decide) (by decide)

private def p53164287 : Perm (Fin 8) := mkPerm (![4,2,0,5,3,1,7,6]) (![2,5,1,4,0,3,7,6]) (by decide) (by decide)

private def p53176284 : Perm (Fin 8) := mkPerm (![4,2,0,6,5,1,7,3]) (![2,5,1,7,0,4,3,6]) (by decide) (by decide)

private def p53412876 : Perm (Fin 8) := mkPerm (![4,2,3,0,1,7,6,5]) (![3,4,1,2,0,7,6,5]) (by decide) (by decide)

private def p53418276 : Perm (Fin 8) := mkPerm (![4,2,3,0,7,1,6,5]) (![3,5,1,2,0,7,6,4]) (by decide) (by decide)

private def p53418726 : Perm (Fin 8) := mkPerm (![4,2,3,0,7,6,1,5]) (![3,6,1,2,0,7,5,4]) (by decide) (by decide)

private def p53481276 : Perm (Fin 8) := mkPerm (![4,2,3,7,0,1,6,5]) (![4,5,1,2,0,7,6,3]) (by decide) (by decide)

private def p53487126 : Perm (Fin 8) := mkPerm (![4,2,3,7,6,0,1,5]) (![5,6,1,2,0,7,4,3]) (by decide) (by decide)

private def p53612874 : Perm (Fin 8) := mkPerm (![4,2,5,0,1,7,6,3]) (![3,4,1,7,0,2,6,5]) (by decide) (by decide)

private def p53641287 : Perm (Fin 8) := mkPerm (![4,2,5,3,0,1,7,6]) (![4,5,1,3,0,2,7,6]) (by decide) (by decide)

private def p53641827 : Perm (Fin 8) := mkPerm (![4,2,5,3,0,7,1,6]) (![4,6,1,3,0,2,7,5]) (by decide) (by decide)

private def p53641872 : Perm (Fin 8) := mkPerm (![4,2,5,3,0,7,6,1]) (![4,7,1,3,0,2,6,5]) (by decide) (by decide)

private def p53648127 : Perm (Fin 8) := mkPerm (![4,2,5,3,7,0,1,6]) (![5,6,1,3,0,2,7,4]) (by decide) (by decide)

private def p53648172 : Perm (Fin 8) := mkPerm (![4,2,5,3,7,0,6,1]) (![5,7,1,3,0,2,6,4]) (by decide) (by decide)

private def p53648712 : Perm (Fin 8) := mkPerm (![4,2,5,3,7,6,0,1]) (![6,7,1,3,0,2,5,4]) (by decide) (by decide)

private def p53687124 : Perm (Fin 8) := mkPerm (![4,2,5,7,6,0,1,3]) (![5,6,1,7,0,2,4,3]) (by decide) (by decide)

private def p53761284 : Perm (Fin 8) := mkPerm (![4,2,6,5,0,1,7,3]) (![4,5,1,7,0,3,2,6]) (by decide) (by decide)

private def p53768124 : Perm (Fin 8) := mkPerm (![4,2,6,5,7,0,1,3]) (![5,6,1,7,0,3,2,4]) (by decide) (by decide)

private def p53781462 : Perm (Fin 8) := mkPerm (![4,2,6,7,0,3,5,1]) (![4,7,1,5,0,6,2,3]) (by decide) (by decide)

private def p53781624 : Perm (Fin 8) := mkPerm (![4,2,6,7,0,5,1,3]) (![4,6,1,7,0,5,2,3]) (by decide) (by decide)

private def p53784612 : Perm (Fin 8) := mkPerm (![4,2,6,7,3,5,0,1]) (![6,7,1,4,0,5,2,3]) (by decide) (by decide)

private def p53816724 : Perm (Fin 8) := mkPerm (![4,2,7,0,5,6,1,3]) (![3,6,1,7,0,4,5,2]) (by decide) (by decide)

private def p54168723 : Perm (Fin 8) := mkPerm (![4,3,0,5,7,6,1,2]) (![2,6,7,1,0,3,5,4]) (by decide) (by decide)

private def p54176823 : Perm (Fin 8) := mkPerm (![4,3,0,6,5,7,1,2]) (![2,6,7,1,0,4,3,5]) (by decide) (by decide)

private def p54178263 : Perm (Fin 8) := mkPerm (![4,3,0,6,7,1,5,2]) (![2,5,7,1,0,6,3,4]) (by decide) (by decide)

private def p54178623 : Perm (Fin 8) := mkPerm (![4,3,0,6,7,5,1,2]) (![2,6,7,1,0,5,3,4]) (by decide) (by decide)

private def p54186723 : Perm (Fin 8) := mkPerm (![4,3,0,7,5,6,1,2]) (![2,6,7,1,0,4,5,3]) (by decide) (by decide)

private def p54612873 : Perm (Fin 8) := mkPerm (![4,3,5,0,1,7,6,2]) (![3,4,7,1,0,2,6,5]) (by decide) (by decide)

private def p54618723 : Perm (Fin 8) := mkPerm (![4,3,5,0,7,6,1,2]) (![3,6,7,1,0,2,5,4]) (by decide) (by decide)

private def p54681273 : Perm (Fin 8) := mkPerm (![4,3,5,7,0,1,6,2]) (![4,5,7,1,0,2,6,3]) (by decide) (by decide)

private def p54681723 : Perm (Fin 8) := mkPerm (![4,3,5,7,0,6,1,2]) (![4,6,7,1,0,2,5,3]) (by decide) (by decide)

private def p54687123 : Perm (Fin 8) := mkPerm (![4,3,5,7,6,0,1,2]) (![5,6,7,1,0,2,4,3]) (by decide) (by decide)

private def p54712863 : Perm (Fin 8) := mkPerm (![4,3,6,0,1,7,5,2]) (![3,4,7,1,0,6,2,5]) (by decide) (by decide)

private def p54718623 : Perm (Fin 8) := mkPerm (![4,3,6,0,7,5,1,2]) (![3,6,7,1,0,5,2,4]) (by decide) (by decide)

private def p54761283 : Perm (Fin 8) := mkPerm (![4,3,6,5,0,1,7,2]) (![4,5,7,1,0,3,2,6]) (by decide) (by decide)

private def p54761823 : Perm (Fin 8) := mkPerm (![4,3,6,5,0,7,1,2]) (![4,6,7,1,0,3,2,5]) (by decide) (by decide)

private def p54768123 : Perm (Fin 8) := mkPerm (![4,3,6,5,7,0,1,2]) (![5,6,7,1,0,3,2,4]) (by decide) (by decide)

private def p54781263 : Perm (Fin 8) := mkPerm (![4,3,6,7,0,1,5,2]) (![4,5,7,1,0,6,2,3]) (by decide) (by decide)

private def p54781623 : Perm (Fin 8) := mkPerm (![4,3,6,7,0,5,1,2]) (![4,6,7,1,0,5,2,3]) (by decide) (by decide)

private def p54786123 : Perm (Fin 8) := mkPerm (![4,3,6,7,5,0,1,2]) (![5,6,7,1,0,4,2,3]) (by decide) (by decide)

private def p54816723 : Perm (Fin 8) := mkPerm (![4,3,7,0,5,6,1,2]) (![3,6,7,1,0,4,5,2]) (by decide) (by decide)

private def p54861273 : Perm (Fin 8) := mkPerm (![4,3,7,5,0,1,6,2]) (![4,5,7,1,0,3,6,2]) (by decide) (by decide)

private def p54861723 : Perm (Fin 8) := mkPerm (![4,3,7,5,0,6,1,2]) (![4,6,7,1,0,3,5,2]) (by decide) (by decide)

private def p54867123 : Perm (Fin 8) := mkPerm (![4,3,7,5,6,0,1,2]) (![5,6,7,1,0,3,4,2]) (by decide) (by decide)

private def p56132874 : Perm (Fin 8) := mkPerm (![4,5,0,2,1,7,6,3]) (![2,4,3,7,0,1,6,5]) (by decide) (by decide)

private def p56142873 : Perm (Fin 8) := mkPerm (![4,5,0,3,1,7,6,2]) (![2,4,7,3,0,1,6,5]) (by decide) (by decide)

private def p56148723 : Perm (Fin 8) := mkPerm (![4,5,0,3,7,6,1,2]) (![2,6,7,3,0,1,5,4]) (by decide) (by decide)

private def p56183274 : Perm (Fin 8) := mkPerm (![4,5,0,7,2,1,6,3]) (![2,5,4,7,0,1,6,3]) (by decide) (by decide)

private def p56213874 : Perm (Fin 8) := mkPerm (![4,5,1,0,2,7,6,3]) (![3,2,4,7,0,1,6,5]) (by decide) (by decide)

private def p56214387 : Perm (Fin 8) := mkPerm (![4,5,1,0,3,2,7,6]) (![3,2,5,4,0,1,7,6]) (by decide) (by decide)

private def p56214837 : Perm (Fin 8) := mkPerm (![4,5,1,0,3,7,2,6]) (![3,2,6,4,0,1,7,5]) (by decide) (by decide)

private def p56214873 : Perm (Fin 8) := mkPerm (![4,5,1,0,3,7,6,2]) (![3,2,7,4,0,1,6,5]) (by decide) (by decide)

private def p56218374 : Perm (Fin 8) := mkPerm (![4,5,1,0,7,2,6,3]) (![3,2,5,7,0,1,6,4]) (by decide) (by decide)

private def p56218437 : Perm (Fin 8) := mkPerm (![4,5,1,0,7,3,2,6]) (![3,2,6,5,0,1,7,4]) (by decide) (by decide)

private def p56231874 : Perm (Fin 8) := mkPerm (![4,5,1,2,0,7,6,3]) (![4,2,3,7,0,1,6,5]) (by decide) (by decide)

private def p56238714 : Perm (Fin 8) := mkPerm (![4,5,1,2,7,6,0,3]) (![6,2,3,7,0,1,5,4]) (by decide) (by decide)

private def p56241387 : Perm (Fin 8) := mkPerm (![4,5,1,3,0,2,7,6]) (![4,2,5,3,0,1,7,6]) (by decide) (by decide)

private def p56248713 : Perm (Fin 8) := mkPerm (![4,5,1,3,7,6,0,2]) (![6,2,7,3,0,1,5,4]) (by decide) (by decide)

private def p56281437 : Perm (Fin 8) := mkPerm (![4,5,1,7,0,3,2,6]) (![4,2,6,5,0,1,7,3]) (by decide) (by decide)

private def p56283714 : Perm (Fin 8) := mkPerm (![4,5,1,7,2,6,0,3]) (![6,2,4,7,0,1,5,3]) (by decide) (by decide)

private def p56287134 : Perm (Fin 8) := mkPerm (![4,5,1,7,6,0,2,3]) (![5,2,6,7,0,1,4,3]) (by decide) (by decide)

private def p56312874 : Perm (Fin 8) := mkPerm (![4,5,2,0,1,7,6,3]) (![3,4,2,7,0,1,6,5]) (by decide) (by decide)

private def p56314287 : Perm (Fin 8) := mkPerm (![4,5,2,0,3,1,7,6]) (![3,5,2,4,0,1,7,6]) (by decide) (by decide)

private def p56314872 : Perm (Fin 8) := mkPerm (![4,5,2,0,3,7,6,1]) (![3,7,2,4,0,1,6,5]) (by decide) (by decide)

private def p56318724 : Perm (Fin 8) := mkPerm (![4,5,2,0,7,6,1,3]) (![3,6,2,7,0,1,5,4]) (by decide) (by decide)

private def p56341287 : Perm (Fin 8) := mkPerm (![4,5,2,3,0,1,7,6]) (![4,5,2,3,0,1,7,6]) (by decide) (by decide)

private def p56341827 : Perm (Fin 8) := mkPerm (![4,5,2,3,0,7,1,6]) (![4,6,2,3,0,1,7,5]) (by decide) (by decide)

private def p56341872 : Perm (Fin 8) := mkPerm (![4,5,2,3,0,7,6,1]) (![4,7,2,3,0,1,6,5]) (by decide) (by decide)

private def p56348127 : Perm (Fin 8) := mkPerm (![4,5,2,3,7,0,1,6]) (![5,6,2,3,0,1,7,4]) (by decide) (by decide)

private def p56348172 : Perm (Fin 8) := mkPerm (![4,5,2,3,7,0,6,1]) (![5,7,2,3,0,1,6,4]) (by decide) (by decide)

private def p56348712 : Perm (Fin 8) := mkPerm (![4,5,2,3,7,6,0,1]) (![6,7,2,3,0,1,5,4]) (by decide) (by decide)

private def p56381472 : Perm (Fin 8) := mkPerm (![4,5,2,7,0,3,6,1]) (![4,7,2,5,0,1,6,3]) (by decide) (by decide)

private def p56381724 : Perm (Fin 8) := mkPerm (![4,5,2,7,0,6,1,3]) (![4,6,2,7,0,1,5,3]) (by decide) (by decide)

private def p56384712 : Perm (Fin 8) := mkPerm (![4,5,2,7,3,6,0,1]) (![6,7,2,4,0,1,5,3]) (by decide) (by decide)

private def p56387124 : Perm (Fin 8) := mkPerm (![4,5,2,7,6,0,1,3]) (![5,6,2,7,0,1,4,3]) (by decide) (by decide)

private def p56412873 : Perm (Fin 8) := mkPerm (![4,5,3,0,1,7,6,2]) (![3,4,7,2,0,1,6,5]) (by decide) (by decide)

private def p56418723 : Perm (Fin 8) := mkPerm (![4,5,3,0,7,6,1,2]) (![3,6,7,2,0,1,5,4]) (by decide) (by decide)

private def p56487123 : Perm (Fin 8) := mkPerm (![4,5,3,7,6,0,1,2]) (![5,6,7,2,0,1,4,3]) (by decide) (by decide)

private def p56813274 : Perm (Fin 8) := mkPerm (![4,5,7,0,2,1,6,3]) (![3,5,4,7,0,1,6,2]) (by decide) (by decide)

private def p56814723 : Perm (Fin 8) := mkPerm (![4,5,7,0,3,6,1,2]) (![3,6,7,4,0,1,5,2]) (by decide) (by decide)

private def p56821374 : Perm (Fin 8) := mkPerm (![4,5,7,1,0,2,6,3]) (![4,3,5,7,0,1,6,2]) (by decide) (by decide)

private def p56821437 : Perm (Fin 8) := mkPerm (![4,5,7,1,0,3,2,6]) (![4,3,6,5,0,1,7,2]) (by decide) (by decide)

private def p56821473 : Perm (Fin 8) := mkPerm (![4,5,7,1,0,3,6,2]) (![4,3,7,5,0,1,6,2]) (by decide) (by decide)

private def p56821734 : Perm (Fin 8) := mkPerm (![4,5,7,1,0,6,2,3]) (![4,3,6,7,0,1,5,2]) (by decide) (by decide)

private def p56824137 : Perm (Fin 8) := mkPerm (![4,5,7,1,3,0,2,6]) (![5,3,6,4,0,1,7,2]) (by decide) (by decide)

private def p56824713 : Perm (Fin 8) := mkPerm (![4,5,7,1,3,6,0,2]) (![6,3,7,4,0,1,5,2]) (by decide) (by decide)

private def p56831427 : Perm (Fin 8) := mkPerm (![4,5,7,2,0,3,1,6]) (![4,6,3,5,0,1,7,2]) (by decide) (by decide)

private def p56831472 : Perm (Fin 8) := mkPerm (![4,5,7,2,0,3,6,1]) (![4,7,3,5,0,1,6,2]) (by decide) (by decide)

private def p56831724 : Perm (Fin 8) := mkPerm (![4,5,7,2,0,6,1,3]) (![4,6,3,7,0,1,5,2]) (by decide) (by decide)

private def p56834127 : Perm (Fin 8) := mkPerm (![4,5,7,2,3,0,1,6]) (![5,6,3,4,0,1,7,2]) (by decide) (by decide)

private def p56834712 : Perm (Fin 8) := mkPerm (![4,5,7,2,3,6,0,1]) (![6,7,3,4,0,1,5,2]) (by decide) (by decide)

private def p56837124 : Perm (Fin 8) := mkPerm (![4,5,7,2,6,0,1,3]) (![5,6,3,7,0,1,4,2]) (by decide) (by decide)

private def p56847123 : Perm (Fin 8) := mkPerm (![4,5,7,3,6,0,1,2]) (![5,6,7,3,0,1,4,2]) (by decide) (by decide)

private def p57214386 : Perm (Fin 8) := mkPerm (![4,6,1,0,3,2,7,5]) (![3,2,5,4,0,7,1,6]) (by decide) (by decide)

private def p57238164 : Perm (Fin 8) := mkPerm (![4,6,1,2,7,0,5,3]) (![5,2,3,7,0,6,1,4]) (by decide) (by decide)

private def p57238614 : Perm (Fin 8) := mkPerm (![4,6,1,2,7,5,0,3]) (![6,2,3,7,0,5,1,4]) (by decide) (by decide)

private def p57241386 : Perm (Fin 8) := mkPerm (![4,6,1,3,0,2,7,5]) (![4,2,5,3,0,7,1,6]) (by decide) (by decide)

private def p57281634 : Perm (Fin 8) := mkPerm (![4,6,1,7,0,5,2,3]) (![4,2,6,7,0,5,1,3]) (by decide) (by decide)

private def p57286134 : Perm (Fin 8) := mkPerm (![4,6,1,7,5,0,2,3]) (![5,2,6,7,0,4,1,3]) (by decide) (by decide)

private def p57314286 : Perm (Fin 8) := mkPerm (![4,6,2,0,3,1,7,5]) (![3,5,2,4,0,7,1,6]) (by decide) (by decide)

private def p57341286 : Perm (Fin 8) := mkPerm (![4,6,2,3,0,1,7,5]) (![4,5,2,3,0,7,1,6]) (by decide) (by decide)

private def p57348126 : Perm (Fin 8) := mkPerm (![4,6,2,3,7,0,1,5]) (![5,6,2,3,0,7,1,4]) (by decide) (by decide)

private def p57348162 : Perm (Fin 8) := mkPerm (![4,6,2,3,7,0,5,1]) (![5,7,2,3,0,6,1,4]) (by decide) (by decide)

private def p57348612 : Perm (Fin 8) := mkPerm (![4,6,2,3,7,5,0,1]) (![6,7,2,3,0,5,1,4]) (by decide) (by decide)

private def p57381264 : Perm (Fin 8) := mkPerm (![4,6,2,7,0,1,5,3]) (![4,5,2,7,0,6,1,3]) (by decide) (by decide)

private def p57386124 : Perm (Fin 8) := mkPerm (![4,6,2,7,5,0,1,3]) (![5,6,2,7,0,4,1,3]) (by decide) (by decide)

private def p57461283 : Perm (Fin 8) := mkPerm (![4,6,3,5,0,1,7,2]) (![4,5,7,2,0,3,1,6]) (by decide) (by decide)

private def p57461823 : Perm (Fin 8) := mkPerm (![4,6,3,5,0,7,1,2]) (![4,6,7,2,0,3,1,5]) (by decide) (by decide)

private def p57468123 : Perm (Fin 8) := mkPerm (![4,6,3,5,7,0,1,2]) (![5,6,7,2,0,3,1,4]) (by decide) (by decide)

private def p57481263 : Perm (Fin 8) := mkPerm (![4,6,3,7,0,1,5,2]) (![4,5,7,2,0,6,1,3]) (by decide) (by decide)

private def p57481623 : Perm (Fin 8) := mkPerm (![4,6,3,7,0,5,1,2]) (![4,6,7,2,0,5,1,3]) (by decide) (by decide)

private def p57486123 : Perm (Fin 8) := mkPerm (![4,6,3,7,5,0,1,2]) (![5,6,7,2,0,4,1,3]) (by decide) (by decide)

private def p57813264 : Perm (Fin 8) := mkPerm (![4,6,7,0,2,1,5,3]) (![3,5,4,7,0,6,1,2]) (by decide) (by decide)

private def p57814623 : Perm (Fin 8) := mkPerm (![4,6,7,0,3,5,1,2]) (![3,6,7,4,0,5,1,2]) (by decide) (by decide)

private def p57821364 : Perm (Fin 8) := mkPerm (![4,6,7,1,0,2,5,3]) (![4,3,5,7,0,6,1,2]) (by decide) (by decide)

private def p57821436 : Perm (Fin 8) := mkPerm (![4,6,7,1,0,3,2,5]) (![4,3,6,5,0,7,1,2]) (by decide) (by decide)

private def p57821463 : Perm (Fin 8) := mkPerm (![4,6,7,1,0,3,5,2]) (![4,3,7,5,0,6,1,2]) (by decide) (by decide)

private def p57821634 : Perm (Fin 8) := mkPerm (![4,6,7,1,0,5,2,3]) (![4,3,6,7,0,5,1,2]) (by decide) (by decide)

private def p57824136 : Perm (Fin 8) := mkPerm (![4,6,7,1,3,0,2,5]) (![5,3,6,4,0,7,1,2]) (by decide) (by decide)

private def p57824613 : Perm (Fin 8) := mkPerm (![4,6,7,1,3,5,0,2]) (![6,3,7,4,0,5,1,2]) (by decide) (by decide)

private def p57826134 : Perm (Fin 8) := mkPerm (![4,6,7,1,5,0,2,3]) (![5,3,6,7,0,4,1,2]) (by decide) (by decide)

private def p57831426 : Perm (Fin 8) := mkPerm (![4,6,7,2,0,3,1,5]) (![4,6,3,5,0,7,1,2]) (by decide) (by decide)

private def p57831462 : Perm (Fin 8) := mkPerm (![4,6,7,2,0,3,5,1]) (![4,7,3,5,0,6,1,2]) (by decide) (by decide)

private def p57831624 : Perm (Fin 8) := mkPerm (![4,6,7,2,0,5,1,3]) (![4,6,3,7,0,5,1,2]) (by decide) (by decide)

private def p57834126 : Perm (Fin 8) := mkPerm (![4,6,7,2,3,0,1,5]) (![5,6,3,4,0,7,1,2]) (by decide) (by decide)

private def p57846123 : Perm (Fin 8) := mkPerm (![4,6,7,3,5,0,1,2]) (![5,6,7,3,0,4,1,2]) (by decide) (by decide)

private def p58214376 : Perm (Fin 8) := mkPerm (![4,7,1,0,3,2,6,5]) (![3,2,5,4,0,7,6,1]) (by decide) (by decide)

private def p58216734 : Perm (Fin 8) := mkPerm (![4,7,1,0,5,6,2,3]) (![3,2,6,7,0,4,5,1]) (by decide) (by decide)

private def p58241376 : Perm (Fin 8) := mkPerm (![4,7,1,3,0,2,6,5]) (![4,2,5,3,0,7,6,1]) (by decide) (by decide)

private def p58261734 : Perm (Fin 8) := mkPerm (![4,7,1,5,0,6,2,3]) (![4,2,6,7,0,3,5,1]) (by decide) (by decide)

private def p58314276 : Perm (Fin 8) := mkPerm (![4,7,2,0,3,1,6,5]) (![3,5,2,4,0,7,6,1]) (by decide) (by decide)

private def p58316724 : Perm (Fin 8) := mkPerm (![4,7,2,0,5,6,1,3]) (![3,6,2,7,0,4,5,1]) (by decide) (by decide)

private def p58341276 : Perm (Fin 8) := mkPerm (![4,7,2,3,0,1,6,5]) (![4,5,2,3,0,7,6,1]) (by decide) (by decide)

private def p58361274 : Perm (Fin 8) := mkPerm (![4,7,2,5,0,1,6,3]) (![4,5,2,7,0,3,6,1]) (by decide) (by decide)

private def p58461273 : Perm (Fin 8) := mkPerm (![4,7,3,5,0,1,6,2]) (![4,5,7,2,0,3,6,1]) (by decide) (by decide)

private def p58461723 : Perm (Fin 8) := mkPerm (![4,7,3,5,0,6,1,2]) (![4,6,7,2,0,3,5,1]) (by decide) (by decide)

private def p58467123 : Perm (Fin 8) := mkPerm (![4,7,3,5,6,0,1,2]) (![5,6,7,2,0,3,4,1]) (by decide) (by decide)

private def p61783254 : Perm (Fin 8) := mkPerm (![5,0,6,7,2,1,4,3]) (![1,5,4,7,6,0,2,3]) (by decide) (by decide)

private def p61783524 : Perm (Fin 8) := mkPerm (![5,0,6,7,2,4,1,3]) (![1,6,4,7,5,0,2,3]) (by decide) (by decide)

private def p61784253 : Perm (Fin 8) := mkPerm (![5,0,6,7,3,1,4,2]) (![1,5,7,4,6,0,2,3]) (by decide) (by decide)

private def p61784523 : Perm (Fin 8) := mkPerm (![5,0,6,7,3,4,1,2]) (![1,6,7,4,5,0,2,3]) (by decide) (by decide)

private def p62143875 : Perm (Fin 8) := mkPerm (![5,1,0,3,2,7,6,4]) (![2,1,4,3,7,0,6,5]) (by decide) (by decide)

private def p62153874 : Perm (Fin 8) := mkPerm (![5,1,0,4,2,7,6,3]) (![2,1,4,7,3,0,6,5]) (by decide) (by decide)

private def p62158734 : Perm (Fin 8) := mkPerm (![5,1,0,4,7,6,2,3]) (![2,1,6,7,3,0,5,4]) (by decide) (by decide)

private def p62178354 : Perm (Fin 8) := mkPerm (![5,1,0,6,7,2,4,3]) (![2,1,5,7,6,0,3,4]) (by decide) (by decide)

private def p62178435 : Perm (Fin 8) := mkPerm (![5,1,0,6,7,3,2,4]) (![2,1,6,5,7,0,3,4]) (by decide) (by decide)

private def p62184375 : Perm (Fin 8) := mkPerm (![5,1,0,7,3,2,6,4]) (![2,1,5,4,7,0,6,3]) (by decide) (by decide)

private def p62413875 : Perm (Fin 8) := mkPerm (![5,1,3,0,2,7,6,4]) (![3,1,4,2,7,0,6,5]) (by decide) (by decide)

private def p62587134 : Perm (Fin 8) := mkPerm (![5,1,4,7,6,0,2,3]) (![5,1,6,7,2,0,4,3]) (by decide) (by decide)

private def p62781354 : Perm (Fin 8) := mkPerm (![5,1,6,7,0,2,4,3]) (![4,1,5,7,6,0,2,3]) (by decide) (by decide)

private def p62781435 : Perm (Fin 8) := mkPerm (![5,1,6,7,0,3,2,4]) (![4,1,6,5,7,0,2,3]) (by decide) (by decide)

private def p62783154 : Perm (Fin 8) := mkPerm (![5,1,6,7,2,0,4,3]) (![5,1,4,7,6,0,2,3]) (by decide) (by decide)

private def p62783514 : Perm (Fin 8) := mkPerm (![5,1,6,7,2,4,0,3]) (![6,1,4,7,5,0,2,3]) (by decide) (by decide)

private def p63142875 : Perm (Fin 8) := mkPerm (![5,2,0,3,1,7,6,4]) (![2,4,1,3,7,0,6,5]) (by decide) (by decide)

private def p63172854 : Perm (Fin 8) := mkPerm (![5,2,0,6,1,7,4,3]) (![2,4,1,7,6,0,3,5]) (by decide) (by decide)

private def p63178254 : Perm (Fin 8) := mkPerm (![5,2,0,6,7,1,4,3]) (![2,5,1,7,6,0,3,4]) (by decide) (by decide)

private def p63412875 : Perm (Fin 8) := mkPerm (![5,2,3,0,1,7,6,4]) (![3,4,1,2,7,0,6,5]) (by decide) (by decide)

private def p63418725 : Perm (Fin 8) := mkPerm (![5,2,3,0,7,6,1,4]) (![3,6,1,2,7,0,5,4]) (by decide) (by decide)

private def p63481725 : Perm (Fin 8) := mkPerm (![5,2,3,7,0,6,1,4]) (![4,6,1,2,7,0,5,3]) (by decide) (by decide)

private def p63487125 : Perm (Fin 8) := mkPerm (![5,2,3,7,6,0,1,4]) (![5,6,1,2,7,0,4,3]) (by decide) (by decide)

private def p63587124 : Perm (Fin 8) := mkPerm (![5,2,4,7,6,0,1,3]) (![5,6,1,7,2,0,4,3]) (by decide) (by decide)

private def p63712854 : Perm (Fin 8) := mkPerm (![5,2,6,0,1,7,4,3]) (![3,4,1,7,6,0,2,5]) (by decide) (by decide)

private def p63718452 : Perm (Fin 8) := mkPerm (![5,2,6,0,7,3,4,1]) (![3,7,1,5,6,0,2,4]) (by decide) (by decide)

private def p63748512 : Perm (Fin 8) := mkPerm (![5,2,6,3,7,4,0,1]) (![6,7,1,3,5,0,2,4]) (by decide) (by decide)

private def p63781524 : Perm (Fin 8) := mkPerm (![5,2,6,7,0,4,1,3]) (![4,6,1,7,5,0,2,3]) (by decide) (by decide)

private def p63784125 : Perm (Fin 8) := mkPerm (![5,2,6,7,3,0,1,4]) (![5,6,1,4,7,0,2,3]) (by decide) (by decide)

private def p63784152 : Perm (Fin 8) := mkPerm (![5,2,6,7,3,0,4,1]) (![5,7,1,4,6,0,2,3]) (by decide) (by decide)

private def p63784512 : Perm (Fin 8) := mkPerm (![5,2,6,7,3,4,0,1]) (![6,7,1,4,5,0,2,3]) (by decide) (by decide)

private def p63847125 : Perm (Fin 8) := mkPerm (![5,2,7,3,6,0,1,4]) (![5,6,1,3,7,0,4,2]) (by decide) (by decide)

private def p64158723 : Perm (Fin 8) := mkPerm (![5,3,0,4,7,6,1,2]) (![2,6,7,1,3,0,5,4]) (by decide) (by decide)

private def p64178253 : Perm (Fin 8) := mkPerm (![5,3,0,6,7,1,4,2]) (![2,5,7,1,6,0,3,4]) (by decide) (by decide)

private def p64512873 : Perm (Fin 8) := mkPerm (![5,3,4,0,1,7,6,2]) (![3,4,7,1,2,0,6,5]) (by decide) (by decide)

private def p64518723 : Perm (Fin 8) := mkPerm (![5,3,4,0,7,6,1,2]) (![3,6,7,1,2,0,5,4]) (by decide) (by decide)

private def p64587123 : Perm (Fin 8) := mkPerm (![5,3,4,7,6,0,1,2]) (![5,6,7,1,2,0,4,3]) (by decide) (by decide)

private def p64712853 : Perm (Fin 8) := mkPerm (![5,3,6,0,1,7,4,2]) (![3,4,7,1,6,0,2,5]) (by decide) (by decide)

private def p64718523 : Perm (Fin 8) := mkPerm (![5,3,6,0,7,4,1,2]) (![3,6,7,1,5,0,2,4]) (by decide) (by decide)

private def p64751283 : Perm (Fin 8) := mkPerm (![5,3,6,4,0,1,7,2]) (![4,5,7,1,3,0,2,6]) (by decide) (by decide)

private def p64751823 : Perm (Fin 8) := mkPerm (![5,3,6,4,0,7,1,2]) (![4,6,7,1,3,0,2,5]) (by decide) (by decide)

private def p64758123 : Perm (Fin 8) := mkPerm (![5,3,6,4,7,0,1,2]) (![5,6,7,1,3,0,2,4]) (by decide) (by decide)

private def p64781523 : Perm (Fin 8) := mkPerm (![5,3,6,7,0,4,1,2]) (![4,6,7,1,5,0,2,3]) (by decide) (by decide)

private def p64785123 : Perm (Fin 8) := mkPerm (![5,3,6,7,4,0,1,2]) (![5,6,7,1,4,0,2,3]) (by decide) (by decide)

private def p64815723 : Perm (Fin 8) := mkPerm (![5,3,7,0,4,6,1,2]) (![3,6,7,1,4,0,5,2]) (by decide) (by decide)

private def p64857123 : Perm (Fin 8) := mkPerm (![5,3,7,4,6,0,1,2]) (![5,6,7,1,3,0,4,2]) (by decide) (by decide)

private def p67132854 : Perm (Fin 8) := mkPerm (![5,6,0,2,1,7,4,3]) (![2,4,3,7,6,0,1,5]) (by decide) (by decide)

private def p67148523 : Perm (Fin 8) := mkPerm (![5,6,0,3,7,4,1,2]) (![2,6,7,3,5,0,1,4]) (by decide) (by decide)

private def p67183254 : Perm (Fin 8) := mkPerm (![5,6,0,7,2,1,4,3]) (![2,5,4,7,6,0,1,3]) (by decide) (by decide)

private def p67183524 : Perm (Fin 8) := mkPerm (![5,6,0,7,2,4,1,3]) (![2,6,4,7,5,0,1,3]) (by decide) (by decide)

private def p67184253 : Perm (Fin 8) := mkPerm (![5,6,0,7,3,1,4,2]) (![2,5,7,4,6,0,1,3]) (by decide) (by decide)

private def p67184523 : Perm (Fin 8) := mkPerm (![5,6,0,7,3,4,1,2]) (![2,6,7,4,5,0,1,3]) (by decide) (by decide)

private def p67213854 : Perm (Fin 8) := mkPerm (![5,6,1,0,2,7,4,3]) (![3,2,4,7,6,0,1,5]) (by decide) (by decide)

private def p67214385 : Perm (Fin 8) := mkPerm (![5,6,1,0,3,2,7,4]) (![3,2,5,4,7,0,1,6]) (by decide) (by decide)

private def p67214853 : Perm (Fin 8) := mkPerm (![5,6,1,0,3,7,4,2]) (![3,2,7,4,6,0,1,5]) (by decide) (by decide)

private def p67215384 : Perm (Fin 8) := mkPerm (![5,6,1,0,4,2,7,3]) (![3,2,5,7,4,0,1,6]) (by decide) (by decide)

private def p67215834 : Perm (Fin 8) := mkPerm (![5,6,1,0,4,7,2,3]) (![3,2,6,7,4,0,1,5]) (by decide) (by decide)

private def p67218354 : Perm (Fin 8) := mkPerm (![5,6,1,0,7,2,4,3]) (![3,2,5,7,6,0,1,4]) (by decide) (by decide)

private def p67218435 : Perm (Fin 8) := mkPerm (![5,6,1,0,7,3,2,4]) (![3,2,6,5,7,0,1,4]) (by decide) (by decide)

private def p67241385 : Perm (Fin 8) := mkPerm (![5,6,1,3,0,2,7,4]) (![4,2,5,3,7,0,1,6]) (by decide) (by decide)

private def p67248153 : Perm (Fin 8) := mkPerm (![5,6,1,3,7,0,4,2]) (![5,2,7,3,6,0,1,4]) (by decide) (by decide)

private def p67248513 : Perm (Fin 8) := mkPerm (![5,6,1,3,7,4,0,2]) (![6,2,7,3,5,0,1,4]) (by decide) (by decide)

private def p67258134 : Perm (Fin 8) := mkPerm (![5,6,1,4,7,0,2,3]) (![5,2,6,7,3,0,1,4]) (by decide) (by decide)

private def p67281354 : Perm (Fin 8) := mkPerm (![5,6,1,7,0,2,4,3]) (![4,2,5,7,6,0,1,3]) (by decide) (by decide)

private def p67281435 : Perm (Fin 8) := mkPerm (![5,6,1,7,0,3,2,4]) (![4,2,6,5,7,0,1,3]) (by decide) (by decide)

private def p67283154 : Perm (Fin 8) := mkPerm (![5,6,1,7,2,0,4,3]) (![5,2,4,7,6,0,1,3]) (by decide) (by decide)

private def p67283514 : Perm (Fin 8) := mkPerm (![5,6,1,7,2,4,0,3]) (![6,2,4,7,5,0,1,3]) (by decide) (by decide)

private def p67314285 : Perm (Fin 8) := mkPerm (![5,6,2,0,3,1,7,4]) (![3,5,2,4,7,0,1,6]) (by decide) (by decide)

private def p67318254 : Perm (Fin 8) := mkPerm (![5,6,2,0,7,1,4,3]) (![3,5,2,7,6,0,1,4]) (by decide) (by decide)

private def p67341285 : Perm (Fin 8) := mkPerm (![5,6,2,3,0,1,7,4]) (![4,5,2,3,7,0,1,6]) (by decide) (by decide)

private def p67341825 : Perm (Fin 8) := mkPerm (![5,6,2,3,0,7,1,4]) (![4,6,2,3,7,0,1,5]) (by decide) (by decide)

private def p67348512 : Perm (Fin 8) := mkPerm (![5,6,2,3,7,4,0,1]) (![6,7,2,3,5,0,1,4]) (by decide) (by decide)

private def p67358124 : Perm (Fin 8) := mkPerm (![5,6,2,4,7,0,1,3]) (![5,6,2,7,3,0,1,4]) (by decide) (by decide)

private def p67381254 : Perm (Fin 8) := mkPerm (![5,6,2,7,0,1,4,3]) (![4,5,2,7,6,0,1,3]) (by decide) (by decide)

private def p67381524 : Perm (Fin 8) := mkPerm (![5,6,2,7,0,4,1,3]) (![4,6,2,7,5,0,1,3]) (by decide) (by decide)

private def p67384125 : Perm (Fin 8) := mkPerm (![5,6,2,7,3,0,1,4]) (![5,6,2,4,7,0,1,3]) (by decide) (by decide)

private def p67384152 : Perm (Fin 8) := mkPerm (![5,6,2,7,3,0,4,1]) (![5,7,2,4,6,0,1,3]) (by decide) (by decide)

private def p67415823 : Perm (Fin 8) := mkPerm (![5,6,3,0,4,7,1,2]) (![3,6,7,2,4,0,1,5]) (by decide) (by decide)

private def p67418253 : Perm (Fin 8) := mkPerm (![5,6,3,0,7,1,4,2]) (![3,5,7,2,6,0,1,4]) (by decide) (by decide)

private def p67451283 : Perm (Fin 8) := mkPerm (![5,6,3,4,0,1,7,2]) (![4,5,7,2,3,0,1,6]) (by decide) (by decide)

private def p67451823 : Perm (Fin 8) := mkPerm (![5,6,3,4,0,7,1,2]) (![4,6,7,2,3,0,1,5]) (by decide) (by decide)

private def p67458123 : Perm (Fin 8) := mkPerm (![5,6,3,4,7,0,1,2]) (![5,6,7,2,3,0,1,4]) (by decide) (by decide)

private def p67481253 : Perm (Fin 8) := mkPerm (![5,6,3,7,0,1,4,2]) (![4,5,7,2,6,0,1,3]) (by decide) (by decide)

private def p67485123 : Perm (Fin 8) := mkPerm (![5,6,3,7,4,0,1,2]) (![5,6,7,2,4,0,1,3]) (by decide) (by decide)

private def p67813254 : Perm (Fin 8) := mkPerm (![5,6,7,0,2,1,4,3]) (![3,5,4,7,6,0,1,2]) (by decide) (by decide)

private def p67813524 : Perm (Fin 8) := mkPerm (![5,6,7,0,2,4,1,3]) (![3,6,4,7,5,0,1,2]) (by decide) (by decide)

private def p67814253 : Perm (Fin 8) := mkPerm (![5,6,7,0,3,1,4,2]) (![3,5,7,4,6,0,1,2]) (by decide) (by decide)

private def p67814523 : Perm (Fin 8) := mkPerm (![5,6,7,0,3,4,1,2]) (![3,6,7,4,5,0,1,2]) (by decide) (by decide)

private def p67821354 : Perm (Fin 8) := mkPerm (![5,6,7,1,0,2,4,3]) (![4,3,5,7,6,0,1,2]) (by decide) (by decide)

private def p67821435 : Perm (Fin 8) := mkPerm (![5,6,7,1,0,3,2,4]) (![4,3,6,5,7,0,1,2]) (by decide) (by decide)

private def p67821453 : Perm (Fin 8) := mkPerm (![5,6,7,1,0,3,4,2]) (![4,3,7,5,6,0,1,2]) (by decide) (by decide)

private def p67821534 : Perm (Fin 8) := mkPerm (![5,6,7,1,0,4,2,3]) (![4,3,6,7,5,0,1,2]) (by decide) (by decide)

private def p67823154 : Perm (Fin 8) := mkPerm (![5,6,7,1,2,0,4,3]) (![5,3,4,7,6,0,1,2]) (by decide) (by decide)

private def p67823514 : Perm (Fin 8) := mkPerm (![5,6,7,1,2,4,0,3]) (![6,3,4,7,5,0,1,2]) (by decide) (by decide)

private def p67824135 : Perm (Fin 8) := mkPerm (![5,6,7,1,3,0,2,4]) (![5,3,6,4,7,0,1,2]) (by decide) (by decide)

private def p67824153 : Perm (Fin 8) := mkPerm (![5,6,7,1,3,0,4,2]) (![5,3,7,4,6,0,1,2]) (by decide) (by decide)

private def p67824513 : Perm (Fin 8) := mkPerm (![5,6,7,1,3,4,0,2]) (![6,3,7,4,5,0,1,2]) (by decide) (by decide)

private def p67825134 : Perm (Fin 8) := mkPerm (![5,6,7,1,4,0,2,3]) (![5,3,6,7,4,0,1,2]) (by decide) (by decide)

private def p67831254 : Perm (Fin 8) := mkPerm (![5,6,7,2,0,1,4,3]) (![4,5,3,7,6,0,1,2]) (by decide) (by decide)

private def p67831425 : Perm (Fin 8) := mkPerm (![5,6,7,2,0,3,1,4]) (![4,6,3,5,7,0,1,2]) (by decide) (by decide)

private def p67831452 : Perm (Fin 8) := mkPerm (![5,6,7,2,0,3,4,1]) (![4,7,3,5,6,0,1,2]) (by decide) (by decide)

private def p67831524 : Perm (Fin 8) := mkPerm (![5,6,7,2,0,4,1,3]) (![4,6,3,7,5,0,1,2]) (by decide) (by decide)

private def p67834125 : Perm (Fin 8) := mkPerm (![5,6,7,2,3,0,1,4]) (![5,6,3,4,7,0,1,2]) (by decide) (by decide)

private def p67834152 : Perm (Fin 8) := mkPerm (![5,6,7,2,3,0,4,1]) (![5,7,3,4,6,0,1,2]) (by decide) (by decide)

private def p67834512 : Perm (Fin 8) := mkPerm (![5,6,7,2,3,4,0,1]) (![6,7,3,4,5,0,1,2]) (by decide) (by decide)

private def p67835124 : Perm (Fin 8) := mkPerm (![5,6,7,2,4,0,1,3]) (![5,6,3,7,4,0,1,2]) (by decide) (by decide)

private def p67841253 : Perm (Fin 8) := mkPerm (![5,6,7,3,0,1,4,2]) (![4,5,7,3,6,0,1,2]) (by decide) (by decide)

private def p67841523 : Perm (Fin 8) := mkPerm (![5,6,7,3,0,4,1,2]) (![4,6,7,3,5,0,1,2]) (by decide) (by decide)

private def p67845123 : Perm (Fin 8) := mkPerm (![5,6,7,3,4,0,1,2]) (![5,6,7,3,4,0,1,2]) (by decide) (by decide)

private def p68214375 : Perm (Fin 8) := mkPerm (![5,7,1,0,3,2,6,4]) (![3,2,5,4,7,0,6,1]) (by decide) (by decide)

private def p68215734 : Perm (Fin 8) := mkPerm (![5,7,1,0,4,6,2,3]) (![3,2,6,7,4,0,5,1]) (by decide) (by decide)

private def p68241375 : Perm (Fin 8) := mkPerm (![5,7,1,3,0,2,6,4]) (![4,2,5,3,7,0,6,1]) (by decide) (by decide)

private def p68257134 : Perm (Fin 8) := mkPerm (![5,7,1,4,6,0,2,3]) (![5,2,6,7,3,0,4,1]) (by decide) (by decide)

private def p68314275 : Perm (Fin 8) := mkPerm (![5,7,2,0,3,1,6,4]) (![3,5,2,4,7,0,6,1]) (by decide) (by decide)

private def p68341275 : Perm (Fin 8) := mkPerm (![5,7,2,3,0,1,6,4]) (![4,5,2,3,7,0,6,1]) (by decide) (by decide)

private def p68341725 : Perm (Fin 8) := mkPerm (![5,7,2,3,0,6,1,4]) (![4,6,2,3,7,0,5,1]) (by decide) (by decide)

private def p68357124 : Perm (Fin 8) := mkPerm (![5,7,2,4,6,0,1,3]) (![5,6,2,7,3,0,4,1]) (by decide) (by decide)

private def p68415723 : Perm (Fin 8) := mkPerm (![5,7,3,0,4,6,1,2]) (![3,6,7,2,4,0,5,1]) (by decide) (by decide)

private def p68457123 : Perm (Fin 8) := mkPerm (![5,7,3,4,6,0,1,2]) (![5,6,7,2,3,0,4,1]) (by decide) (by decide)

private def p72143865 : Perm (Fin 8) := mkPerm (![6,1,0,3,2,7,5,4]) (![2,1,4,3,7,6,0,5]) (by decide) (by decide)

private def p72158634 : Perm (Fin 8) := mkPerm (![6,1,0,4,7,5,2,3]) (![2,1,6,7,3,5,0,4]) (by decide) (by decide)

private def p72184365 : Perm (Fin 8) := mkPerm (![6,1,0,7,3,2,5,4]) (![2,1,5,4,7,6,0,3]) (by decide) (by decide)

private def p72184635 : Perm (Fin 8) := mkPerm (![6,1,0,7,3,5,2,4]) (![2,1,6,4,7,5,0,3]) (by decide) (by decide)

private def p72185364 : Perm (Fin 8) := mkPerm (![6,1,0,7,4,2,5,3]) (![2,1,5,7,4,6,0,3]) (by decide) (by decide)

private def p72185634 : Perm (Fin 8) := mkPerm (![6,1,0,7,4,5,2,3]) (![2,1,6,7,4,5,0,3]) (by decide) (by decide)

private def p72413865 : Perm (Fin 8) := mkPerm (![6,1,3,0,2,7,5,4]) (![3,1,4,2,7,6,0,5]) (by decide) (by decide)

private def p72581634 : Perm (Fin 8) := mkPerm (![6,1,4,7,0,5,2,3]) (![4,1,6,7,2,5,0,3]) (by decide) (by decide)

private def p72586134 : Perm (Fin 8) := mkPerm (![6,1,4,7,5,0,2,3]) (![5,1,6,7,2,4,0,3]) (by decide) (by decide)

private def p72814365 : Perm (Fin 8) := mkPerm (![6,1,7,0,3,2,5,4]) (![3,1,5,4,7,6,0,2]) (by decide) (by decide)

private def p72814635 : Perm (Fin 8) := mkPerm (![6,1,7,0,3,5,2,4]) (![3,1,6,4,7,5,0,2]) (by decide) (by decide)

private def p72815364 : Perm (Fin 8) := mkPerm (![6,1,7,0,4,2,5,3]) (![3,1,5,7,4,6,0,2]) (by decide) (by decide)

private def p72815634 : Perm (Fin 8) := mkPerm (![6,1,7,0,4,5,2,3]) (![3,1,6,7,4,5,0,2]) (by decide) (by decide)

private def p73142865 : Perm (Fin 8) := mkPerm (![6,2,0,3,1,7,5,4]) (![2,4,1,3,7,6,0,5]) (by decide) (by decide)

private def p73412865 : Perm (Fin 8) := mkPerm (![6,2,3,0,1,7,5,4]) (![3,4,1,2,7,6,0,5]) (by decide) (by decide)

private def p73418265 : Perm (Fin 8) := mkPerm (![6,2,3,0,7,1,5,4]) (![3,5,1,2,7,6,0,4]) (by decide) (by decide)

private def p73481625 : Perm (Fin 8) := mkPerm (![6,2,3,7,0,5,1,4]) (![4,6,1,2,7,5,0,3]) (by decide) (by decide)

private def p73581264 : Perm (Fin 8) := mkPerm (![6,2,4,7,0,1,5,3]) (![4,5,1,7,2,6,0,3]) (by decide) (by decide)

private def p73586124 : Perm (Fin 8) := mkPerm (![6,2,4,7,5,0,1,3]) (![5,6,1,7,2,4,0,3]) (by decide) (by decide)

private def p73815624 : Perm (Fin 8) := mkPerm (![6,2,7,0,4,5,1,3]) (![3,6,1,7,4,5,0,2]) (by decide) (by decide)

private def p73841265 : Perm (Fin 8) := mkPerm (![6,2,7,3,0,1,5,4]) (![4,5,1,3,7,6,0,2]) (by decide) (by decide)

private def p73846125 : Perm (Fin 8) := mkPerm (![6,2,7,3,5,0,1,4]) (![5,6,1,3,7,4,0,2]) (by decide) (by decide)

private def p74518263 : Perm (Fin 8) := mkPerm (![6,3,4,0,7,1,5,2]) (![3,5,7,1,2,6,0,4]) (by decide) (by decide)

private def p74586123 : Perm (Fin 8) := mkPerm (![6,3,4,7,5,0,1,2]) (![5,6,7,1,2,4,0,3]) (by decide) (by decide)

private def p74851263 : Perm (Fin 8) := mkPerm (![6,3,7,4,0,1,5,2]) (![4,5,7,1,3,6,0,2]) (by decide) (by decide)

private def p74851623 : Perm (Fin 8) := mkPerm (![6,3,7,4,0,5,1,2]) (![4,6,7,1,3,5,0,2]) (by decide) (by decide)

private def p74856123 : Perm (Fin 8) := mkPerm (![6,3,7,4,5,0,1,2]) (![5,6,7,1,3,4,0,2]) (by decide) (by decide)

private def p78214365 : Perm (Fin 8) := mkPerm (![6,7,1,0,3,2,5,4]) (![3,2,5,4,7,6,0,1]) (by decide) (by decide)

private def p78214635 : Perm (Fin 8) := mkPerm (![6,7,1,0,3,5,2,4]) (![3,2,6,4,7,5,0,1]) (by decide) (by decide)

private def p78215364 : Perm (Fin 8) := mkPerm (![6,7,1,0,4,2,5,3]) (![3,2,5,7,4,6,0,1]) (by decide) (by decide)

private def p78215634 : Perm (Fin 8) := mkPerm (![6,7,1,0,4,5,2,3]) (![3,2,6,7,4,5,0,1]) (by decide) (by decide)

private def p78241365 : Perm (Fin 8) := mkPerm (![6,7,1,3,0,2,5,4]) (![4,2,5,3,7,6,0,1]) (by decide) (by decide)

private def p78246135 : Perm (Fin 8) := mkPerm (![6,7,1,3,5,0,2,4]) (![5,2,6,3,7,4,0,1]) (by decide) (by decide)

private def p78251634 : Perm (Fin 8) := mkPerm (![6,7,1,4,0,5,2,3]) (![4,2,6,7,3,5,0,1]) (by decide) (by decide)

private def p78256134 : Perm (Fin 8) := mkPerm (![6,7,1,4,5,0,2,3]) (![5,2,6,7,3,4,0,1]) (by decide) (by decide)

private def p78314265 : Perm (Fin 8) := mkPerm (![6,7,2,0,3,1,5,4]) (![3,5,2,4,7,6,0,1]) (by decide) (by decide)

private def p78315624 : Perm (Fin 8) := mkPerm (![6,7,2,0,4,5,1,3]) (![3,6,2,7,4,5,0,1]) (by decide) (by decide)

private def p78341265 : Perm (Fin 8) := mkPerm (![6,7,2,3,0,1,5,4]) (![4,5,2,3,7,6,0,1]) (by decide) (by decide)

private def p78341625 : Perm (Fin 8) := mkPerm (![6,7,2,3,0,5,1,4]) (![4,6,2,3,7,5,0,1]) (by decide) (by decide)

private def p78346125 : Perm (Fin 8) := mkPerm (![6,7,2,3,5,0,1,4]) (![5,6,2,3,7,4,0,1]) (by decide) (by decide)

private def p78351264 : Perm (Fin 8) := mkPerm (![6,7,2,4,0,1,5,3]) (![4,5,2,7,3,6,0,1]) (by decide) (by decide)

private def p78415263 : Perm (Fin 8) := mkPerm (![6,7,3,0,4,1,5,2]) (![3,5,7,2,4,6,0,1]) (by decide) (by decide)

private def p78415623 : Perm (Fin 8) := mkPerm (![6,7,3,0,4,5,1,2]) (![3,6,7,2,4,5,0,1]) (by decide) (by decide)

private def p78451263 : Perm (Fin 8) := mkPerm (![6,7,3,4,0,1,5,2]) (![4,5,7,2,3,6,0,1]) (by decide) (by decide)

private def p78456123 : Perm (Fin 8) := mkPerm (![6,7,3,4,5,0,1,2]) (![5,6,7,2,3,4,0,1]) (by decide) (by decide)

private def table : List {p : Perm (Fin 8) // Reached p} := [
⟨p21543876,rename (Reached.transpose (rp21543876)) (by decide)⟩,
⟨p21548736,rename (rp21548736) (by decide)⟩,
⟨p21584376,rename (rp21584376) (by decide)⟩,
⟨p21584736,rename (rp21584736) (by decide)⟩,
⟨p21648735,rename (rp21648735) (by decide)⟩,
⟨p21653874,rename (Reached.transpose (rp21584376)) (by decide)⟩,
⟨p21658374,rename (rp21658374) (by decide)⟩,
⟨p21658734,rename (rp21658734) (by decide)⟩,
⟨p21684375,rename (Reached.transpose (rp21658374)) (by decide)⟩,
⟨p21685734,rename (rp21685734) (by decide)⟩,
⟨p21743865,rename (Reached.transpose (rp21548736)) (by decide)⟩,
⟨p21748365,rename (Reached.transpose (rp21648735)) (by decide)⟩,
⟨p21753864,rename (Reached.transpose (rp21584736)) (by decide)⟩,
⟨p21758634,rename (rp21758634) (by decide)⟩,
⟨p21784365,rename (Reached.transpose (rp21658734)) (by decide)⟩,
⟨p21784635,rename (Reached.transpose (rp21758634)) (by decide)⟩,
⟨p21785364,rename (Reached.transpose (rp21685734)) (by decide)⟩,
⟨p21785634,rename (Reached.transpose (rp21785634)) (by decide)⟩,
⟨p25143876,rename (rp25143876) (by decide)⟩,
⟨p25148376,rename (rp25148376) (by decide)⟩,
⟨p25148736,rename (rp25148736) (by decide)⟩,
⟨p25413876,rename (rp25413876) (by decide)⟩,
⟨p25481736,rename (rp25481736) (by decide)⟩,
⟨p26153874,rename (rp26153874) (by decide)⟩,
⟨p26158734,rename (rp26158734) (by decide)⟩,
⟨p26184375,rename (rp26184375) (by decide)⟩,
⟨p26413875,rename (rp26413875) (by decide)⟩,
⟨p26418735,rename (rp26418735) (by decide)⟩,
⟨p26518374,rename (rp26518374) (by decide)⟩,
⟨p26518734,rename (rp26518734) (by decide)⟩,
⟨p26581734,rename (rp26581734) (by decide)⟩,
⟨p26587134,rename (rp26587134) (by decide)⟩,
⟨p26857134,rename (rp26857134) (by decide)⟩,
⟨p27184365,rename (rp27184365) (by decide)⟩,
⟨p27184635,rename (rp27184635) (by decide)⟩,
⟨p27185364,rename (rp27185364) (by decide)⟩,
⟨p27185634,rename (rp27185634) (by decide)⟩,
⟨p27413865,rename (rp27413865) (by decide)⟩,
⟨p27418365,rename (rp27418365) (by decide)⟩,
⟨p27586134,rename (rp27586134) (by decide)⟩,
⟨p27814365,rename (rp27814365) (by decide)⟩,
⟨p27814635,rename (rp27814635) (by decide)⟩,
⟨p27815364,rename (rp27815364) (by decide)⟩,
⟨p27815634,rename (rp27815634) (by decide)⟩,
⟨p27841365,rename (rp27841365) (by decide)⟩,
⟨p27856134,rename (rp27856134) (by decide)⟩,
⟨p31542876,rename (Reached.transpose (rp25143876)) (by decide)⟩,
⟨p31584276,rename (Reached.transpose (rp26153874)) (by decide)⟩,
⟨p31642875,rename (Reached.transpose (rp25148376)) (by decide)⟩,
⟨p31658274,rename (Reached.transpose (rp26184375)) (by decide)⟩,
⟨p31658724,rename (Reached.transpose (rp27184365)) (by decide)⟩,
⟨p31685724,rename (Reached.transpose (rp27185364)) (by decide)⟩,
⟨p31742865,rename (Reached.transpose (rp25148736)) (by decide)⟩,
⟨p31758624,rename (Reached.transpose (rp27184635)) (by decide)⟩,
⟨p31784265,rename (Reached.transpose (rp26158734)) (by decide)⟩,
⟨p31785624,rename (Reached.transpose (rp27185634)) (by decide)⟩,
⟨p32154876,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32154876))))) (by decide)⟩,
⟨p32158476,rename (rp32158476) (by decide)⟩,
⟨p32158746,rename (rp32158746) (by decide)⟩,
⟨p32164875,rename (Reached.transpose (rp32158476)) (by decide)⟩,
⟨p32165487,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp21543876))))) (by decide)⟩,
⟨p32165847,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp25143876))))) (by decide)⟩,
⟨p32165874,rename (rp32165874) (by decide)⟩,
⟨p32168475,rename (Reached.transpose (rp32168475)) (by decide)⟩,
⟨p32168547,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp25413876))))) (by decide)⟩,
⟨p32168574,rename (rp32168574) (by decide)⟩,
⟨p32168745,rename (rp32168745) (by decide)⟩,
⟨p32174865,rename (Reached.transpose (rp32158746)) (by decide)⟩,
⟨p32175486,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp25143876)))) (by decide)⟩,
⟨p32175846,rename (Reached.transpose (rp32175846)) (by decide)⟩,
⟨p32175864,rename (rp32175864) (by decide)⟩,
⟨p32176485,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp25413876)))) (by decide)⟩,
⟨p32176845,rename (rp32176845) (by decide)⟩,
⟨p32178465,rename (Reached.transpose (rp32168745)) (by decide)⟩,
⟨p32178546,rename (Reached.transpose (rp32176845)) (by decide)⟩,
⟨p32178564,rename (rp32178564) (by decide)⟩,
⟨p32178645,rename (Reached.transpose (rp32178645)) (by decide)⟩,
⟨p32185476,rename (Reached.transpose (rp32165874)) (by decide)⟩,
⟨p32185746,rename (Reached.transpose (rp32175864)) (by decide)⟩,
⟨p32186475,rename (Reached.transpose (rp32168574)) (by decide)⟩,
⟨p32186745,rename (Reached.transpose (rp32178564)) (by decide)⟩,
⟨p32514876,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32158476))))) (by decide)⟩,
⟨p32518746,rename (rp32518746) (by decide)⟩,
⟨p32541876,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32165874)))) (by decide)⟩,
⟨p32548176,rename (rp32548176) (by decide)⟩,
⟨p32548716,rename (Reached.transpose (Reached.reflect (rp27856134))) (by decide)⟩,
⟨p32581746,rename (rp32581746) (by decide)⟩,
⟨p32584176,rename (rp32584176) (by decide)⟩,
⟨p32615847,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp25148376))))) (by decide)⟩,
⟨p32615874,rename (rp32615874) (by decide)⟩,
⟨p32618475,rename (rp32618475) (by decide)⟩,
⟨p32618745,rename (rp32618745) (by decide)⟩,
⟨p32641875,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32615874)))) (by decide)⟩,
⟨p32651487,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp21584376))))) (by decide)⟩,
⟨p32651874,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32651874)))) (by decide)⟩,
⟨p32658174,rename (rp32658174) (by decide)⟩,
⟨p32658714,rename (Reached.transpose (Reached.reflect (rp27815634))) (by decide)⟩,
⟨p32681745,rename (rp32681745) (by decide)⟩,
⟨p32685714,rename (Reached.transpose (Reached.reflect (rp27814635))) (by decide)⟩,
⟨p32687145,rename (rp32687145) (by decide)⟩,
⟨p32716485,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp26413875)))) (by decide)⟩,
⟨p32716845,rename (rp32716845) (by decide)⟩,
⟨p32718564,rename (rp32718564) (by decide)⟩,
⟨p32718645,rename (rp32718645) (by decide)⟩,
⟨p32741865,rename (rp32741865) (by decide)⟩,
⟨p32751486,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp26153874)))) (by decide)⟩,
⟨p32751846,rename (rp32751846) (by decide)⟩,
⟨p32758614,rename (Reached.transpose (Reached.reflect (rp27815364))) (by decide)⟩,
⟨p32761845,rename (rp32761845) (by decide)⟩,
⟨p32768145,rename (rp32768145) (by decide)⟩,
⟨p32781465,rename (rp32781465) (by decide)⟩,
⟨p32781546,rename (rp32781546) (by decide)⟩,
⟨p32781564,rename (rp32781564) (by decide)⟩,
⟨p32781645,rename (rp32781645) (by decide)⟩,
⟨p32784165,rename (rp32784165) (by decide)⟩,
⟨p32784615,rename (Reached.transpose (Reached.reflect (rp27841365))) (by decide)⟩,
⟨p32785146,rename (rp32785146) (by decide)⟩,
⟨p32785614,rename (Reached.transpose (Reached.reflect (rp27814365))) (by decide)⟩,
⟨p32786145,rename (rp32786145) (by decide)⟩,
⟨p32815476,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32548176))))) (by decide)⟩,
⟨p32815746,rename (rp32815746) (by decide)⟩,
⟨p32816475,rename (rp32816475) (by decide)⟩,
⟨p32816745,rename (rp32816745) (by decide)⟩,
⟨p32851476,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32584176))))) (by decide)⟩,
⟨p32867145,rename (rp32867145) (by decide)⟩,
⟨p35142876,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32175846))))) (by decide)⟩,
⟨p35184276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32751846))))) (by decide)⟩,
⟨p35214876,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32158746))))) (by decide)⟩,
⟨p35218476,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32518746))))) (by decide)⟩,
⟨p35241876,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32175864)))) (by decide)⟩,
⟨p35248176,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32815746))))) (by decide)⟩,
⟨p35248716,rename (Reached.transpose (Reached.reflect (rp26857134))) (by decide)⟩,
⟨p35281476,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32581746))))) (by decide)⟩,
⟨p35287146,rename (rp35287146) (by decide)⟩,
⟨p35412876,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32176845)))) (by decide)⟩,
⟨p35481276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32781546))))) (by decide)⟩,
⟨p35487126,rename (Reached.transpose (Reached.reflect (rp32867145))) (by decide)⟩,
⟨p35821746,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp35287146))))) (by decide)⟩,
⟨p35841276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32785146))))) (by decide)⟩,
⟨p36152874,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32751846)))) (by decide)⟩,
⟨p36215487,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp21548736))))) (by decide)⟩,
⟨p36215847,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp25148736))))) (by decide)⟩,
⟨p36215874,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32741865)))) (by decide)⟩,
⟨p36218475,rename (rp36218475) (by decide)⟩,
⟨p36218745,rename (rp36218745) (by decide)⟩,
⟨p36251487,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp21584736))))) (by decide)⟩,
⟨p36281547,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp25481736))))) (by decide)⟩,
⟨p36287145,rename (rp36287145) (by decide)⟩,
⟨p36412875,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32716845)))) (by decide)⟩,
⟨p36512874,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32761845)))) (by decide)⟩,
⟨p36518274,rename (rp36518274) (by decide)⟩,
⟨p36581274,rename (rp36581274) (by decide)⟩,
⟨p36587124,rename (Reached.transpose (Reached.reflect (rp32816745))) (by decide)⟩,
⟨p36821745,rename (Reached.reflect (Reached.transpose (rp36287145))) (by decide)⟩,
⟨p36827145,rename (Reached.reflect (Reached.transpose (rp35287146))) (by decide)⟩,
⟨p36857124,rename (Reached.transpose (Reached.reflect (rp32815746))) (by decide)⟩,
⟨p37216485,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp27413865)))) (by decide)⟩,
⟨p37216845,rename (rp37216845) (by decide)⟩,
⟨p37218564,rename (rp37218564) (by decide)⟩,
⟨p37218645,rename (rp37218645) (by decide)⟩,
⟨p37412865,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp37216845)))) (by decide)⟩,
⟨p37586124,rename (Reached.transpose (Reached.reflect (rp32816475))) (by decide)⟩,
⟨p37815624,rename (Reached.reflect (Reached.transpose (rp32658174))) (by decide)⟩,
⟨p37821465,rename (Reached.reflect (Reached.transpose (rp32786145))) (by decide)⟩,
⟨p37821546,rename (Reached.reflect (Reached.transpose (rp32867145))) (by decide)⟩,
⟨p37821564,rename (Reached.reflect (Reached.transpose (rp32768145))) (by decide)⟩,
⟨p37821645,rename (Reached.reflect (Reached.transpose (rp32687145))) (by decide)⟩,
⟨p37824165,rename (Reached.reflect (Reached.transpose (rp32785146))) (by decide)⟩,
⟨p37841265,rename (Reached.reflect (Reached.transpose (rp32784165))) (by decide)⟩,
⟨p37846125,rename (Reached.reflect (Reached.transpose (rp32584176))) (by decide)⟩,
⟨p37856124,rename (Reached.reflect (Reached.transpose (rp32548176))) (by decide)⟩,
⟨p38215476,rename (Reached.reflect (Reached.transpose (rp27856134))) (by decide)⟩,
⟨p38215746,rename (Reached.reflect (Reached.transpose (rp26857134))) (by decide)⟩,
⟨p38216475,rename (Reached.reflect (Reached.transpose (rp27586134))) (by decide)⟩,
⟨p38216745,rename (Reached.reflect (Reached.transpose (rp26587134))) (by decide)⟩,
⟨p41532876,rename (Reached.transpose (rp25413876)) (by decide)⟩,
⟨p41538276,rename (Reached.transpose (rp26413875)) (by decide)⟩,
⟨p41538726,rename (Reached.transpose (rp27413865)) (by decide)⟩,
⟨p41638725,rename (Reached.transpose (rp27418365)) (by decide)⟩,
⟨p41658723,rename (Reached.transpose (rp27814365)) (by decide)⟩,
⟨p41683275,rename (Reached.transpose (rp26518374)) (by decide)⟩,
⟨p41685723,rename (Reached.transpose (rp27815364)) (by decide)⟩,
⟨p41738265,rename (Reached.transpose (rp26418735)) (by decide)⟩,
⟨p41758623,rename (Reached.transpose (rp27814635)) (by decide)⟩,
⟨p41783265,rename (Reached.transpose (rp26518734)) (by decide)⟩,
⟨p41785623,rename (Reached.transpose (rp27815634)) (by decide)⟩,
⟨p42153876,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32158476)))) (by decide)⟩,
⟨p42165873,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32548176)))) (by decide)⟩,
⟨p42168375,rename (Reached.transpose (rp32618475)) (by decide)⟩,
⟨p42168537,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp26413875))))) (by decide)⟩,
⟨p42168573,rename (Reached.transpose (rp32816475)) (by decide)⟩,
⟨p42173865,rename (Reached.transpose (rp32518746)) (by decide)⟩,
⟨p42175386,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp25148376)))) (by decide)⟩,
⟨p42175863,rename (Reached.transpose (rp32815746)) (by decide)⟩,
⟨p42178365,rename (Reached.transpose (rp32618745)) (by decide)⟩,
⟨p42178536,rename (Reached.transpose (rp32716845)) (by decide)⟩,
⟨p42178563,rename (Reached.transpose (rp32816745)) (by decide)⟩,
⟨p42178635,rename (Reached.transpose (rp32718645)) (by decide)⟩,
⟨p42185376,rename (Reached.transpose (rp32615874)) (by decide)⟩,
⟨p42186735,rename (Reached.transpose (rp32718564)) (by decide)⟩,
⟨p42513876,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32168475))))) (by decide)⟩,
⟨p42518376,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32618475))))) (by decide)⟩,
⟨p42518736,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp36218475))))) (by decide)⟩,
⟨p42531876,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32168574)))) (by decide)⟩,
⟨p42538176,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32816475))))) (by decide)⟩,
⟨p42538716,rename (Reached.transpose (Reached.reflect (rp27586134))) (by decide)⟩,
⟨p42613875,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32618475)))) (by decide)⟩,
⟨p42618735,rename (rp42618735) (by decide)⟩,
⟨p42651387,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp21658374)))) (by decide)⟩,
⟨p42651837,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp26184375))))) (by decide)⟩,
⟨p42651873,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32658174)))) (by decide)⟩,
⟨p42658713,rename (Reached.transpose (Reached.reflect (rp27185634))) (by decide)⟩,
⟨p42685713,rename (Reached.transpose (Reached.reflect (rp27184635))) (by decide)⟩,
⟨p42713865,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp36218475)))) (by decide)⟩,
⟨p42718365,rename (Reached.transpose (rp42618735)) (by decide)⟩,
⟨p42758613,rename (Reached.transpose (Reached.reflect (rp27185364))) (by decide)⟩,
⟨p42761385,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp26518374)))) (by decide)⟩,
⟨p42761835,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp36518274)))) (by decide)⟩,
⟨p42781365,rename (rp42781365) (by decide)⟩,
⟨p42785613,rename (Reached.transpose (Reached.reflect (rp27184365))) (by decide)⟩,
⟨p43152876,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32158746)))) (by decide)⟩,
⟨p43162875,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32518746)))) (by decide)⟩,
⟨p43165287,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp21548736)))) (by decide)⟩,
⟨p43165872,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp27856134)))) (by decide)⟩,
⟨p43168275,rename (Reached.transpose (rp36218475)) (by decide)⟩,
⟨p43168527,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp27413865))))) (by decide)⟩,
⟨p43168572,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp27586134)))) (by decide)⟩,
⟨p43175286,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp25148736)))) (by decide)⟩,
⟨p43175862,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp26857134)))) (by decide)⟩,
⟨p43178265,rename (Reached.transpose (rp36218745)) (by decide)⟩,
⟨p43178526,rename (Reached.transpose (rp37216845)) (by decide)⟩,
⟨p43178562,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp26587134)))) (by decide)⟩,
⟨p43178625,rename (Reached.transpose (rp37218645)) (by decide)⟩,
⟨p43185276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32741865))))) (by decide)⟩,
⟨p43186725,rename (Reached.transpose (rp37218564)) (by decide)⟩,
⟨p43512876,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32168745)))) (by decide)⟩,
⟨p43581276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32781465))))) (by decide)⟩,
⟨p43587126,rename (Reached.transpose (Reached.reflect (rp32786145))) (by decide)⟩,
⟨p43612875,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32618745)))) (by decide)⟩,
⟨p43615287,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp21648735)))) (by decide)⟩,
⟨p43618275,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp42618735)))) (by decide)⟩,
⟨p43618527,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp27418365))))) (by decide)⟩,
⟨p43651287,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp21658734)))) (by decide)⟩,
⟨p43651827,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp27184365))))) (by decide)⟩,
⟨p43651872,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp27815634)))) (by decide)⟩,
⟨p43658127,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp27814365))))) (by decide)⟩,
⟨p43658172,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp27185634)))) (by decide)⟩,
⟨p43658712,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp21785634)))) (by decide)⟩,
⟨p43681275,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp42781365))))) (by decide)⟩,
⟨p43685127,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp27841365))))) (by decide)⟩,
⟨p43685712,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp21758634)))) (by decide)⟩,
⟨p43687125,rename (Reached.transpose (Reached.reflect (rp32781645))) (by decide)⟩,
⟨p43712865,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp36218745)))) (by decide)⟩,
⟨p43716285,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp26418735)))) (by decide)⟩,
⟨p43718562,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp26581734)))) (by decide)⟩,
⟨p43751286,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp26158734)))) (by decide)⟩,
⟨p43758612,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp21685734)))) (by decide)⟩,
⟨p43761285,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp26518734)))) (by decide)⟩,
⟨p43768125,rename (Reached.transpose (Reached.reflect (rp32781564))) (by decide)⟩,
⟨p43781562,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp26518734)))) (by decide)⟩,
⟨p43781625,rename (Reached.transpose (Reached.reflect (rp42781365))) (by decide)⟩,
⟨p43785126,rename (Reached.transpose (Reached.reflect (rp32784165))) (by decide)⟩,
⟨p43785162,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp26158734)))) (by decide)⟩,
⟨p43785612,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp21658734)))) (by decide)⟩,
⟨p43786125,rename (Reached.transpose (Reached.reflect (rp32781465))) (by decide)⟩,
⟨p43816725,rename (Reached.reflect (Reached.transpose (rp36581274))) (by decide)⟩,
⟨p43851276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32784165))))) (by decide)⟩,
⟨p43857126,rename (Reached.transpose (Reached.reflect (rp32785146))) (by decide)⟩,
⟨p43867125,rename (Reached.transpose (Reached.reflect (rp32781546))) (by decide)⟩,
⟨p45132876,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32176845))))) (by decide)⟩,
⟨p45138276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32716845))))) (by decide)⟩,
⟨p45138726,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp37216845))))) (by decide)⟩,
⟨p45183276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32761845))))) (by decide)⟩,
⟨p45213876,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32168745))))) (by decide)⟩,
⟨p45218376,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32618745))))) (by decide)⟩,
⟨p45218736,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp36218745))))) (by decide)⟩,
⟨p45231876,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32178564)))) (by decide)⟩,
⟨p45238176,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32816745))))) (by decide)⟩,
⟨p45238716,rename (Reached.transpose (Reached.reflect (rp26587134))) (by decide)⟩,
⟨p45281376,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32681745))))) (by decide)⟩,
⟨p45287136,rename (Reached.transpose (Reached.reflect (rp36287145))) (by decide)⟩,
⟨p45312876,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32178645))))) (by decide)⟩,
⟨p45318276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32718645))))) (by decide)⟩,
⟨p45318726,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp37218645))))) (by decide)⟩,
⟨p45381276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32781645))))) (by decide)⟩,
⟨p45387126,rename (Reached.transpose (Reached.reflect (rp32687145))) (by decide)⟩,
⟨p45813276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32768145))))) (by decide)⟩,
⟨p45821376,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32687145))))) (by decide)⟩,
⟨p45821736,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp36287145))))) (by decide)⟩,
⟨p45823176,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32867145))))) (by decide)⟩,
⟨p45827136,rename (Reached.transpose (Reached.reflect (rp35287146))) (by decide)⟩,
⟨p45831276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32786145))))) (by decide)⟩,
⟨p46183275,rename (Reached.transpose (rp36518274)) (by decide)⟩,
⟨p46215387,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp21648735))))) (by decide)⟩,
⟨p46218375,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp42618735))))) (by decide)⟩,
⟨p46218537,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp26418735))))) (by decide)⟩,
⟨p46231875,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32718564)))) (by decide)⟩,
⟨p46238715,rename (Reached.transpose (Reached.reflect (rp26581734))) (by decide)⟩,
⟨p46312875,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32718645)))) (by decide)⟩,
⟨p46351287,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp21758634)))) (by decide)⟩,
⟨p46351827,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp27184635))))) (by decide)⟩,
⟨p46351872,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp27815364)))) (by decide)⟩,
⟨p46358127,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp27814635))))) (by decide)⟩,
⟨p46358172,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp27185364)))) (by decide)⟩,
⟨p46358712,rename (Reached.transpose (Reached.reflect (rp21685734))) (by decide)⟩,
⟨p46387125,rename (Reached.transpose (Reached.reflect (rp32681745))) (by decide)⟩,
⟨p46512873,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32768145)))) (by decide)⟩,
⟨p46518723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32781564)))) (by decide)⟩,
⟨p46581273,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp37218564)))) (by decide)⟩,
⟨p46581723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32718564)))) (by decide)⟩,
⟨p46587123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32178564)))) (by decide)⟩,
⟨p46823715,rename (Reached.transpose (Reached.reflect (rp25481736))) (by decide)⟩,
⟨p46835712,rename (Reached.transpose (Reached.reflect (rp21584736))) (by decide)⟩,
⟨p46837125,rename (Reached.transpose (Reached.reflect (rp32581746))) (by decide)⟩,
⟨p46857123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32175864)))) (by decide)⟩,
⟨p47185623,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32658174)))) (by decide)⟩,
⟨p47216385,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp27418365)))) (by decide)⟩,
⟨p47218563,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp36581274)))) (by decide)⟩,
⟨p47231865,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp37218564)))) (by decide)⟩,
⟨p47238165,rename (Reached.transpose (Reached.reflect (rp36581274))) (by decide)⟩,
⟨p47281563,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp36518274)))) (by decide)⟩,
⟨p47285613,rename (Reached.transpose (Reached.reflect (rp26184375))) (by decide)⟩,
⟨p47312865,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp37218645)))) (by decide)⟩,
⟨p47381265,rename (Reached.reflect (Reached.transpose (rp42781365))) (by decide)⟩,
⟨p47381562,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp26518374)))) (by decide)⟩,
⟨p47385612,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp21658374)))) (by decide)⟩,
⟨p47586123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32168574)))) (by decide)⟩,
⟨p47813265,rename (Reached.reflect (Reached.transpose (rp32781564))) (by decide)⟩,
⟨p47815623,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32651874)))) (by decide)⟩,
⟨p47821365,rename (Reached.reflect (Reached.transpose (rp32781645))) (by decide)⟩,
⟨p47821563,rename (Reached.reflect (Reached.transpose (rp32761845))) (by decide)⟩,
⟨p47821635,rename (Reached.reflect (Reached.transpose (rp32681745))) (by decide)⟩,
⟨p47823165,rename (Reached.reflect (Reached.transpose (rp32781546))) (by decide)⟩,
⟨p47825163,rename (Reached.reflect (Reached.transpose (rp32751846))) (by decide)⟩,
⟨p47826135,rename (Reached.reflect (Reached.transpose (rp32581746))) (by decide)⟩,
⟨p47831265,rename (Reached.reflect (Reached.transpose (rp32781465))) (by decide)⟩,
⟨p47835126,rename (Reached.transpose (Reached.reflect (rp32584176))) (by decide)⟩,
⟨p47835162,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp26153874)))) (by decide)⟩,
⟨p47835612,rename (Reached.transpose (Reached.reflect (rp21584376))) (by decide)⟩,
⟨p47851263,rename (Reached.reflect (Reached.transpose (rp32741865))) (by decide)⟩,
⟨p47851623,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32615874)))) (by decide)⟩,
⟨p47856123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32165874)))) (by decide)⟩,
⟨p48216735,rename (Reached.reflect (Reached.transpose (rp26581734))) (by decide)⟩,
⟨p48267135,rename (Reached.reflect (Reached.transpose (rp25481736))) (by decide)⟩,
⟨p48351276,rename (Reached.reflect (Reached.transpose (rp27841365))) (by decide)⟩,
⟨p51648723,rename (Reached.transpose (rp27841365)) (by decide)⟩,
⟨p51732864,rename (Reached.transpose (rp25481736)) (by decide)⟩,
⟨p51783264,rename (Reached.transpose (rp26581734)) (by decide)⟩,
⟨p52143876,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32165874))))) (by decide)⟩,
⟨p52148376,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32615874))))) (by decide)⟩,
⟨p52148736,rename (Reached.transpose (rp32741865)) (by decide)⟩,
⟨p52164387,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp21584376)))) (by decide)⟩,
⟨p52164837,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp26153874))))) (by decide)⟩,
⟨p52164873,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32584176)))) (by decide)⟩,
⟨p52168734,rename (Reached.transpose (rp32781465)) (by decide)⟩,
⟨p52173864,rename (Reached.transpose (rp32581746)) (by decide)⟩,
⟨p52174836,rename (Reached.transpose (rp32751846)) (by decide)⟩,
⟨p52176834,rename (Reached.transpose (rp32781546)) (by decide)⟩,
⟨p52178364,rename (Reached.transpose (rp32681745)) (by decide)⟩,
⟨p52178436,rename (Reached.transpose (rp32761845)) (by decide)⟩,
⟨p52178634,rename (Reached.transpose (rp32781645)) (by decide)⟩,
⟨p52184376,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32651874))))) (by decide)⟩,
⟨p52186734,rename (Reached.transpose (rp32781564)) (by decide)⟩,
⟨p52413876,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32168574))))) (by decide)⟩,
⟨p52614387,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp21658374))))) (by decide)⟩,
⟨p52618437,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp26518374))))) (by decide)⟩,
⟨p52618734,rename (Reached.transpose (rp42781365)) (by decide)⟩,
⟨p52687134,rename (Reached.transpose (Reached.reflect (rp37218645))) (by decide)⟩,
⟨p52714386,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp26184375)))) (by decide)⟩,
⟨p52718436,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp36518274))))) (by decide)⟩,
⟨p52761834,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp36581274)))) (by decide)⟩,
⟨p52768134,rename (Reached.transpose (Reached.reflect (rp37218564))) (by decide)⟩,
⟨p52781436,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp36581274))))) (by decide)⟩,
⟨p52783614,rename (Reached.transpose (Reached.reflect (rp27418365))) (by decide)⟩,
⟨p52814376,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32658174))))) (by decide)⟩,
⟨p53142876,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32175864))))) (by decide)⟩,
⟨p53162874,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32581746)))) (by decide)⟩,
⟨p53164287,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp21584736)))) (by decide)⟩,
⟨p53176284,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp25481736)))) (by decide)⟩,
⟨p53412876,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32178564))))) (by decide)⟩,
⟨p53418276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32718564))))) (by decide)⟩,
⟨p53418726,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp37218564))))) (by decide)⟩,
⟨p53481276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp32781564))))) (by decide)⟩,
⟨p53487126,rename (Reached.transpose (Reached.reflect (rp32768145))) (by decide)⟩,
⟨p53612874,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32681745)))) (by decide)⟩,
⟨p53641287,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp21685734)))) (by decide)⟩,
⟨p53641827,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp27185364))))) (by decide)⟩,
⟨p53641872,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp27814635)))) (by decide)⟩,
⟨p53648127,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp27815364))))) (by decide)⟩,
⟨p53648172,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp27184635)))) (by decide)⟩,
⟨p53648712,rename (Reached.transpose (Reached.reflect (rp21758634))) (by decide)⟩,
⟨p53687124,rename (Reached.transpose (Reached.reflect (rp32718645))) (by decide)⟩,
⟨p53761284,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp26581734)))) (by decide)⟩,
⟨p53768124,rename (Reached.transpose (Reached.reflect (rp32718564))) (by decide)⟩,
⟨p53781462,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp26418735)))) (by decide)⟩,
⟨p53781624,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp42618735)))) (by decide)⟩,
⟨p53784612,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp21648735)))) (by decide)⟩,
⟨p53816724,rename (Reached.reflect (Reached.transpose (rp36518274))) (by decide)⟩,
⟨p54168723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32786145)))) (by decide)⟩,
⟨p54172863,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp35287146)))) (by decide)⟩,
⟨p54176823,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32867145)))) (by decide)⟩,
⟨p54178263,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp36287145)))) (by decide)⟩,
⟨p54178623,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32687145)))) (by decide)⟩,
⟨p54186723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32768145)))) (by decide)⟩,
⟨p54612873,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32687145)))) (by decide)⟩,
⟨p54618723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32781645)))) (by decide)⟩,
⟨p54681273,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp37218645)))) (by decide)⟩,
⟨p54681723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32718645)))) (by decide)⟩,
⟨p54687123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32178645)))) (by decide)⟩,
⟨p54712863,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp36287145)))) (by decide)⟩,
⟨p54718623,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32681745)))) (by decide)⟩,
⟨p54761283,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp26587134)))) (by decide)⟩,
⟨p54761823,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32816745)))) (by decide)⟩,
⟨p54768123,rename (Reached.transpose (Reached.reflect (rp32178564))) (by decide)⟩,
⟨p54781263,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp36218745)))) (by decide)⟩,
⟨p54781623,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32618745)))) (by decide)⟩,
⟨p54786123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32168745)))) (by decide)⟩,
⟨p54816723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32761845)))) (by decide)⟩,
⟨p54861273,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp37216845)))) (by decide)⟩,
⟨p54861723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32716845)))) (by decide)⟩,
⟨p54867123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32176845)))) (by decide)⟩,
⟨p56132874,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32781546)))) (by decide)⟩,
⟨p56142873,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32785146)))) (by decide)⟩,
⟨p56148723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32784165)))) (by decide)⟩,
⟨p56183274,rename (Reached.transpose (rp36581274)) (by decide)⟩,
⟨p56213874,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32781465)))) (by decide)⟩,
⟨p56214387,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp21658734))))) (by decide)⟩,
⟨p56214837,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp26158734))))) (by decide)⟩,
⟨p56214873,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32784165)))) (by decide)⟩,
⟨p56218374,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp42781365)))) (by decide)⟩,
⟨p56218437,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp26518734))))) (by decide)⟩,
⟨p56231874,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32781564)))) (by decide)⟩,
⟨p56238714,rename (Reached.transpose (Reached.reflect (rp26518734))) (by decide)⟩,
⟨p56241387,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp21685734))))) (by decide)⟩,
⟨p56248713,rename (Reached.transpose (Reached.reflect (rp26158734))) (by decide)⟩,
⟨p56281437,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp26581734))))) (by decide)⟩,
⟨p56283714,rename (Reached.transpose (Reached.reflect (rp26418735))) (by decide)⟩,
⟨p56287134,rename (Reached.transpose (Reached.reflect (rp36218745))) (by decide)⟩,
⟨p56312874,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32781645)))) (by decide)⟩,
⟨p56314287,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp21758634))))) (by decide)⟩,
⟨p56314872,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp27841365)))) (by decide)⟩,
⟨p56318724,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp42781365)))) (by decide)⟩,
⟨p56341287,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp21785634))))) (by decide)⟩,
⟨p56341827,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp27185634))))) (by decide)⟩,
⟨p56341872,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp27814365)))) (by decide)⟩,
⟨p56348127,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp27815634))))) (by decide)⟩,
⟨p56348172,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp27184365)))) (by decide)⟩,
⟨p56348712,rename (Reached.transpose (Reached.reflect (rp21658734))) (by decide)⟩,
⟨p56381472,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp27418365)))) (by decide)⟩,
⟨p56381724,rename (Reached.transpose (Reached.reflect (rp42618735))) (by decide)⟩,
⟨p56384712,rename (Reached.transpose (Reached.reflect (rp21648735))) (by decide)⟩,
⟨p56387124,rename (Reached.transpose (Reached.reflect (rp32618745))) (by decide)⟩,
⟨p56412873,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32786145)))) (by decide)⟩,
⟨p56418723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32781465)))) (by decide)⟩,
⟨p56487123,rename (Reached.transpose (Reached.reflect (rp32168745))) (by decide)⟩,
⟨p56813274,rename (Reached.reflect (Reached.transpose (rp37218564))) (by decide)⟩,
⟨p56814723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32741865)))) (by decide)⟩,
⟨p56821374,rename (Reached.reflect (Reached.transpose (rp37218645))) (by decide)⟩,
⟨p56821437,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp26587134))))) (by decide)⟩,
⟨p56821473,rename (Reached.reflect (Reached.transpose (rp37216845))) (by decide)⟩,
⟨p56821734,rename (Reached.reflect (Reached.transpose (rp36218745))) (by decide)⟩,
⟨p56824137,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp26857134))))) (by decide)⟩,
⟨p56824713,rename (Reached.transpose (Reached.reflect (rp25148736))) (by decide)⟩,
⟨p56831427,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp27586134))))) (by decide)⟩,
⟨p56831472,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp27413865)))) (by decide)⟩,
⟨p56831724,rename (Reached.reflect (Reached.transpose (rp36218475))) (by decide)⟩,
⟨p56834127,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp27856134))))) (by decide)⟩,
⟨p56834712,rename (Reached.transpose (Reached.reflect (rp21548736))) (by decide)⟩,
⟨p56837124,rename (Reached.transpose (Reached.reflect (rp32518746))) (by decide)⟩,
⟨p56847123,rename (Reached.transpose (Reached.reflect (rp32158746))) (by decide)⟩,
⟨p57214386,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp27184365)))) (by decide)⟩,
⟨p57218634,rename (Reached.reflect (rp42781365)) (by decide)⟩,
⟨p57238164,rename (Reached.transpose (Reached.reflect (rp36518274))) (by decide)⟩,
⟨p57238614,rename (Reached.transpose (Reached.reflect (rp26518374))) (by decide)⟩,
⟨p57241386,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp27185364)))) (by decide)⟩,
⟨p57281634,rename (Reached.reflect (Reached.transpose (rp42618735))) (by decide)⟩,
⟨p57286134,rename (Reached.transpose (Reached.reflect (rp36218475))) (by decide)⟩,
⟨p57314286,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp27184635)))) (by decide)⟩,
⟨p57341286,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp27185634)))) (by decide)⟩,
⟨p57348126,rename (Reached.transpose (Reached.reflect (rp32658174))) (by decide)⟩,
⟨p57348162,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp26184375)))) (by decide)⟩,
⟨p57348612,rename (Reached.transpose (Reached.reflect (rp21658374))) (by decide)⟩,
⟨p57381264,rename (Reached.reflect (rp42618735)) (by decide)⟩,
⟨p57386124,rename (Reached.transpose (Reached.reflect (rp32618475))) (by decide)⟩,
⟨p57461283,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp27586134)))) (by decide)⟩,
⟨p57461823,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32816475)))) (by decide)⟩,
⟨p57468123,rename (Reached.transpose (Reached.reflect (rp32168574))) (by decide)⟩,
⟨p57481263,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp36218475)))) (by decide)⟩,
⟨p57481623,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32618475)))) (by decide)⟩,
⟨p57486123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32168475)))) (by decide)⟩,
⟨p57813264,rename (Reached.reflect (Reached.transpose (rp32718564))) (by decide)⟩,
⟨p57814623,rename (Reached.reflect (Reached.transpose (rp32615874))) (by decide)⟩,
⟨p57821364,rename (Reached.reflect (Reached.transpose (rp32718645))) (by decide)⟩,
⟨p57821436,rename (Reached.reflect (Reached.transpose (rp32816745))) (by decide)⟩,
⟨p57821463,rename (Reached.reflect (Reached.transpose (rp32716845))) (by decide)⟩,
⟨p57821634,rename (Reached.reflect (Reached.transpose (rp32618745))) (by decide)⟩,
⟨p57824136,rename (Reached.reflect (Reached.transpose (rp32815746))) (by decide)⟩,
⟨p57824613,rename (Reached.transpose (Reached.reflect (rp25148376))) (by decide)⟩,
⟨p57826134,rename (Reached.reflect (Reached.transpose (rp32518746))) (by decide)⟩,
⟨p57831426,rename (Reached.reflect (Reached.transpose (rp32816475))) (by decide)⟩,
⟨p57831462,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp26413875)))) (by decide)⟩,
⟨p57831624,rename (Reached.reflect (Reached.transpose (rp32618475))) (by decide)⟩,
⟨p57834126,rename (Reached.transpose (Reached.reflect (rp32548176))) (by decide)⟩,
⟨p57846123,rename (Reached.transpose (Reached.reflect (rp32158476))) (by decide)⟩,
⟨p58214376,rename (Reached.reflect (Reached.transpose (rp27815634))) (by decide)⟩,
⟨p58216734,rename (Reached.reflect (Reached.transpose (rp26518734))) (by decide)⟩,
⟨p58241376,rename (Reached.reflect (Reached.transpose (rp27814635))) (by decide)⟩,
⟨p58261734,rename (Reached.reflect (Reached.transpose (rp26418735))) (by decide)⟩,
⟨p58314276,rename (Reached.reflect (Reached.transpose (rp27815364))) (by decide)⟩,
⟨p58316724,rename (Reached.reflect (Reached.transpose (rp26518374))) (by decide)⟩,
⟨p58341276,rename (Reached.reflect (Reached.transpose (rp27814365))) (by decide)⟩,
⟨p58361274,rename (Reached.reflect (Reached.transpose (rp27418365))) (by decide)⟩,
⟨p58461273,rename (Reached.reflect (Reached.transpose (rp27413865))) (by decide)⟩,
⟨p58461723,rename (Reached.reflect (Reached.transpose (rp26413875))) (by decide)⟩,
⟨p58467123,rename (Reached.reflect (Reached.transpose (rp25413876))) (by decide)⟩,
⟨p61783254,rename (Reached.transpose (rp26587134)) (by decide)⟩,
⟨p61783524,rename (Reached.transpose (rp27586134)) (by decide)⟩,
⟨p61784253,rename (Reached.transpose (rp26857134)) (by decide)⟩,
⟨p61784523,rename (Reached.transpose (rp27856134)) (by decide)⟩,
⟨p62143875,rename (Reached.transpose (rp32548176)) (by decide)⟩,
⟨p62153874,rename (Reached.transpose (rp32584176)) (by decide)⟩,
⟨p62158734,rename (Reached.transpose (rp32784165)) (by decide)⟩,
⟨p62175834,rename (Reached.transpose (rp32785146)) (by decide)⟩,
⟨p62178354,rename (Reached.transpose (rp32687145)) (by decide)⟩,
⟨p62178435,rename (Reached.transpose (rp32768145)) (by decide)⟩,
⟨p62178453,rename (Reached.transpose (rp32867145)) (by decide)⟩,
⟨p62178534,rename (Reached.transpose (rp32786145)) (by decide)⟩,
⟨p62184375,rename (Reached.transpose (rp32658174)) (by decide)⟩,
⟨p62413875,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32816475)))) (by decide)⟩,
⟨p62587134,rename (Reached.transpose (Reached.reflect (rp37216845))) (by decide)⟩,
⟨p62781354,rename (Reached.reflect (rp37218645)) (by decide)⟩,
⟨p62781435,rename (Reached.reflect (rp37218564)) (by decide)⟩,
⟨p62783154,rename (Reached.reflect (rp37216845)) (by decide)⟩,
⟨p62783514,rename (Reached.transpose (Reached.reflect (rp27413865))) (by decide)⟩,
⟨p63142875,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32815746)))) (by decide)⟩,
⟨p63172854,rename (Reached.transpose (rp35287146)) (by decide)⟩,
⟨p63178254,rename (Reached.transpose (rp36287145)) (by decide)⟩,
⟨p63412875,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32816745)))) (by decide)⟩,
⟨p63418725,rename (Reached.reflect (rp36581274)) (by decide)⟩,
⟨p63481725,rename (Reached.reflect (rp36518274)) (by decide)⟩,
⟨p63487125,rename (Reached.transpose (Reached.reflect (rp32761845))) (by decide)⟩,
⟨p63587124,rename (Reached.transpose (Reached.reflect (rp32716845))) (by decide)⟩,
⟨p63712854,rename (Reached.reflect (rp36287145)) (by decide)⟩,
⟨p63718452,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp25481736)))) (by decide)⟩,
⟨p63748512,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp21584736)))) (by decide)⟩,
⟨p63781254,rename (Reached.reflect (rp36218745)) (by decide)⟩,
⟨p63781524,rename (Reached.reflect (rp36218475)) (by decide)⟩,
⟨p63784125,rename (Reached.transpose (Reached.reflect (rp32741865))) (by decide)⟩,
⟨p63784152,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp25148736)))) (by decide)⟩,
⟨p63784512,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp21548736)))) (by decide)⟩,
⟨p63847125,rename (Reached.transpose (Reached.reflect (rp32751846))) (by decide)⟩,
⟨p64158723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32785146)))) (by decide)⟩,
⟨p64178253,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp35287146)))) (by decide)⟩,
⟨p64512873,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp32867145)))) (by decide)⟩,
⟨p64518723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32781546)))) (by decide)⟩,
⟨p64587123,rename (Reached.transpose (Reached.reflect (rp32176845))) (by decide)⟩,
⟨p64712853,rename (Reached.reflect (rp35287146)) (by decide)⟩,
⟨p64718523,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32581746)))) (by decide)⟩,
⟨p64751283,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp26857134)))) (by decide)⟩,
⟨p64751823,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32815746)))) (by decide)⟩,
⟨p64758123,rename (Reached.transpose (Reached.reflect (rp32175864))) (by decide)⟩,
⟨p64781523,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32518746)))) (by decide)⟩,
⟨p64785123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32158746)))) (by decide)⟩,
⟨p64815723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32751846)))) (by decide)⟩,
⟨p64857123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32175846)))) (by decide)⟩,
⟨p67132854,rename (Reached.reflect (rp32867145)) (by decide)⟩,
⟨p67148523,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32584176)))) (by decide)⟩,
⟨p67183254,rename (Reached.reflect (rp32816745)) (by decide)⟩,
⟨p67183524,rename (Reached.reflect (rp32816475)) (by decide)⟩,
⟨p67184253,rename (Reached.reflect (rp32815746)) (by decide)⟩,
⟨p67184523,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32548176)))) (by decide)⟩,
⟨p67213854,rename (Reached.reflect (rp32786145)) (by decide)⟩,
⟨p67214385,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp27814365)))) (by decide)⟩,
⟨p67214853,rename (Reached.reflect (rp32785146)) (by decide)⟩,
⟨p67215384,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp27841365)))) (by decide)⟩,
⟨p67215834,rename (Reached.reflect (rp32784165)) (by decide)⟩,
⟨p67218354,rename (Reached.reflect (rp32781645)) (by decide)⟩,
⟨p67218435,rename (Reached.reflect (rp32781564)) (by decide)⟩,
⟨p67218453,rename (Reached.reflect (rp32781546)) (by decide)⟩,
⟨p67218534,rename (Reached.reflect (rp32781465)) (by decide)⟩,
⟨p67231854,rename (Reached.reflect (rp32768145)) (by decide)⟩,
⟨p67238154,rename (Reached.reflect (rp32761845)) (by decide)⟩,
⟨p67241385,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp27815364)))) (by decide)⟩,
⟨p67248153,rename (Reached.reflect (rp32751846)) (by decide)⟩,
⟨p67248513,rename (Reached.transpose (Reached.reflect (rp26153874))) (by decide)⟩,
⟨p67258134,rename (Reached.reflect (rp32741865)) (by decide)⟩,
⟨p67281354,rename (Reached.reflect (rp32718645)) (by decide)⟩,
⟨p67281435,rename (Reached.reflect (rp32718564)) (by decide)⟩,
⟨p67283154,rename (Reached.reflect (rp32716845)) (by decide)⟩,
⟨p67283514,rename (Reached.transpose (Reached.reflect (rp26413875))) (by decide)⟩,
⟨p67312854,rename (Reached.reflect (rp32687145)) (by decide)⟩,
⟨p67314285,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp27814635)))) (by decide)⟩,
⟨p67318254,rename (Reached.reflect (rp32681745)) (by decide)⟩,
⟨p67341285,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp27815634)))) (by decide)⟩,
⟨p67341825,rename (Reached.reflect (rp32658174)) (by decide)⟩,
⟨p67348125,rename (Reached.transpose (Reached.reflect (rp32651874))) (by decide)⟩,
⟨p67348512,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp21584376)))) (by decide)⟩,
⟨p67358124,rename (Reached.transpose (Reached.reflect (rp32615874))) (by decide)⟩,
⟨p67381254,rename (Reached.reflect (rp32618745)) (by decide)⟩,
⟨p67381524,rename (Reached.reflect (rp32618475)) (by decide)⟩,
⟨p67384125,rename (Reached.reflect (rp32615874)) (by decide)⟩,
⟨p67384152,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp25148376)))) (by decide)⟩,
⟨p67415823,rename (Reached.reflect (rp32584176)) (by decide)⟩,
⟨p67418253,rename (Reached.reflect (rp32581746)) (by decide)⟩,
⟨p67451283,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp27856134)))) (by decide)⟩,
⟨p67451823,rename (Reached.reflect (rp32548176)) (by decide)⟩,
⟨p67458123,rename (Reached.transpose (Reached.reflect (rp32165874))) (by decide)⟩,
⟨p67481253,rename (Reached.reflect (rp32518746)) (by decide)⟩,
⟨p67485123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32158476)))) (by decide)⟩,
⟨p67813254,rename (Reached.reflect (Reached.transpose (rp32178564))) (by decide)⟩,
⟨p67813524,rename (Reached.reflect (Reached.transpose (rp32168574))) (by decide)⟩,
⟨p67814253,rename (Reached.reflect (Reached.transpose (rp32175864))) (by decide)⟩,
⟨p67814523,rename (Reached.reflect (Reached.transpose (rp32165874))) (by decide)⟩,
⟨p67821354,rename (Reached.reflect (Reached.transpose (rp32178645))) (by decide)⟩,
⟨p67821435,rename (Reached.reflect (rp32178564)) (by decide)⟩,
⟨p67821453,rename (Reached.reflect (Reached.transpose (rp32176845))) (by decide)⟩,
⟨p67821534,rename (Reached.reflect (Reached.transpose (rp32168745))) (by decide)⟩,
⟨p67823154,rename (Reached.reflect (rp32176845)) (by decide)⟩,
⟨p67823514,rename (Reached.transpose (Reached.reflect (rp25413876))) (by decide)⟩,
⟨p67824135,rename (Reached.reflect (rp32175864)) (by decide)⟩,
⟨p67824153,rename (Reached.reflect (Reached.transpose (rp32175846))) (by decide)⟩,
⟨p67824513,rename (Reached.transpose (Reached.reflect (rp25143876))) (by decide)⟩,
⟨p67825134,rename (Reached.reflect (Reached.transpose (rp32158746))) (by decide)⟩,
⟨p67831254,rename (Reached.reflect (rp32168745)) (by decide)⟩,
⟨p67831425,rename (Reached.reflect (rp32168574)) (by decide)⟩,
⟨p67831452,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp25413876)))) (by decide)⟩,
⟨p67831524,rename (Reached.reflect (Reached.transpose (rp32168475))) (by decide)⟩,
⟨p67834125,rename (Reached.reflect (rp32165874)) (by decide)⟩,
⟨p67834152,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp25143876)))) (by decide)⟩,
⟨p67834512,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp21543876)))) (by decide)⟩,
⟨p67835124,rename (Reached.reflect (Reached.transpose (rp32158476))) (by decide)⟩,
⟨p67841253,rename (Reached.reflect (rp32158746)) (by decide)⟩,
⟨p67841523,rename (Reached.reflect (rp32158476)) (by decide)⟩,
⟨p67845123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp32154876)))) (by decide)⟩,
⟨p68214375,rename (Reached.reflect (Reached.transpose (rp27185634))) (by decide)⟩,
⟨p68215734,rename (Reached.reflect (Reached.transpose (rp26158734))) (by decide)⟩,
⟨p68241375,rename (Reached.reflect (Reached.transpose (rp27184635))) (by decide)⟩,
⟨p68257134,rename (Reached.reflect (Reached.transpose (rp25148736))) (by decide)⟩,
⟨p68314275,rename (Reached.reflect (Reached.transpose (rp27185364))) (by decide)⟩,
⟨p68341275,rename (Reached.reflect (Reached.transpose (rp27184365))) (by decide)⟩,
⟨p68341725,rename (Reached.reflect (Reached.transpose (rp26184375))) (by decide)⟩,
⟨p68357124,rename (Reached.reflect (Reached.transpose (rp25148376))) (by decide)⟩,
⟨p68415723,rename (Reached.reflect (Reached.transpose (rp26153874))) (by decide)⟩,
⟨p68457123,rename (Reached.reflect (Reached.transpose (rp25143876))) (by decide)⟩,
⟨p72143865,rename (Reached.reflect (rp27856134)) (by decide)⟩,
⟨p72158634,rename (Reached.reflect (rp27841365)) (by decide)⟩,
⟨p72184365,rename (Reached.reflect (rp27815634)) (by decide)⟩,
⟨p72184635,rename (Reached.reflect (rp27815364)) (by decide)⟩,
⟨p72185364,rename (Reached.reflect (rp27814635)) (by decide)⟩,
⟨p72185634,rename (Reached.reflect (rp27814365)) (by decide)⟩,
⟨p72413865,rename (Reached.reflect (rp27586134)) (by decide)⟩,
⟨p72581634,rename (Reached.reflect (rp27418365)) (by decide)⟩,
⟨p72586134,rename (Reached.reflect (rp27413865)) (by decide)⟩,
⟨p72814365,rename (Reached.reflect (rp27185634)) (by decide)⟩,
⟨p72814635,rename (Reached.reflect (rp27185364)) (by decide)⟩,
⟨p72815364,rename (Reached.reflect (rp27184635)) (by decide)⟩,
⟨p72815634,rename (Reached.reflect (rp27184365)) (by decide)⟩,
⟨p73142865,rename (Reached.reflect (rp26857134)) (by decide)⟩,
⟨p73412865,rename (Reached.reflect (rp26587134)) (by decide)⟩,
⟨p73418265,rename (Reached.reflect (rp26581734)) (by decide)⟩,
⟨p73481265,rename (Reached.reflect (rp26518734)) (by decide)⟩,
⟨p73481625,rename (Reached.reflect (rp26518374)) (by decide)⟩,
⟨p73581264,rename (Reached.reflect (rp26418735)) (by decide)⟩,
⟨p73586124,rename (Reached.reflect (rp26413875)) (by decide)⟩,
⟨p73815624,rename (Reached.reflect (rp26184375)) (by decide)⟩,
⟨p73841265,rename (Reached.reflect (rp26158734)) (by decide)⟩,
⟨p73846125,rename (Reached.reflect (rp26153874)) (by decide)⟩,
⟨p74518263,rename (Reached.reflect (rp25481736)) (by decide)⟩,
⟨p74586123,rename (Reached.reflect (rp25413876)) (by decide)⟩,
⟨p74851263,rename (Reached.reflect (rp25148736)) (by decide)⟩,
⟨p74851623,rename (Reached.reflect (rp25148376)) (by decide)⟩,
⟨p74856123,rename (Reached.reflect (rp25143876)) (by decide)⟩,
⟨p78214365,rename (Reached.reflect (Reached.transpose (rp21785634))) (by decide)⟩,
⟨p78214635,rename (Reached.reflect (Reached.transpose (rp21685734))) (by decide)⟩,
⟨p78215364,rename (Reached.reflect (Reached.transpose (rp21758634))) (by decide)⟩,
⟨p78215634,rename (Reached.reflect (Reached.transpose (rp21658734))) (by decide)⟩,
⟨p78241365,rename (Reached.reflect (rp21758634)) (by decide)⟩,
⟨p78246135,rename (Reached.reflect (Reached.transpose (rp21584736))) (by decide)⟩,
⟨p78251634,rename (Reached.reflect (Reached.transpose (rp21648735))) (by decide)⟩,
⟨p78256134,rename (Reached.reflect (Reached.transpose (rp21548736))) (by decide)⟩,
⟨p78314265,rename (Reached.reflect (rp21685734)) (by decide)⟩,
⟨p78315624,rename (Reached.reflect (Reached.transpose (rp21658374))) (by decide)⟩,
⟨p78341265,rename (Reached.reflect (rp21658734)) (by decide)⟩,
⟨p78341625,rename (Reached.reflect (rp21658374)) (by decide)⟩,
⟨p78346125,rename (Reached.reflect (Reached.transpose (rp21584376))) (by decide)⟩,
⟨p78351264,rename (Reached.reflect (rp21648735)) (by decide)⟩,
⟨p78415263,rename (Reached.reflect (rp21584736)) (by decide)⟩,
⟨p78415623,rename (Reached.reflect (rp21584376)) (by decide)⟩,
⟨p78451263,rename (Reached.reflect (rp21548736)) (by decide)⟩,
⟨p78456123,rename (Reached.reflect (Reached.transpose (rp21543876))) (by decide)⟩
]

def low8 : List (List ℕ) := table.map (fun p => word p.1)

theorem length8 (τ : Perm (Fin 8)) (h : word τ ∈ low8) : Reached τ := by
  obtain ⟨p,_,eq⟩ := List.mem_map.mp h
  exact rename p.2 eq
#print axioms length8
end PermanentMod.Frame41.Cert
