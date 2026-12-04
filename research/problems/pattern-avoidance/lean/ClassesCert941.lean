import ClassesRead41
namespace PermanentMod.Frame41.Cert
open Equiv
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
private def p321 : Perm (Fin 3) := mkPerm (![2,1,0]) (![2,1,0]) (by decide) (by decide)

private theorem rp321 : Reached p321 := rename .triple (by decide)

private def p321654 : Perm (Fin 6) := mkPerm (![2,1,0,5,4,3]) (![2,1,0,5,4,3]) (by decide) (by decide)

private def p321654987 : Perm (Fin 9) := mkPerm (![2,1,0,5,4,3,8,7,6]) (![2,1,0,5,4,3,8,7,6]) (by decide) (by decide)

private theorem rp321654987 : Reached p321654987 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p321654⟩ : Frame 6) (rp321)) (by decide)

private def p326154 : Perm (Fin 6) := mkPerm (![2,1,5,0,4,3]) (![3,1,0,5,4,2]) (by decide) (by decide)

private def p321659487 : Perm (Fin 9) := mkPerm (![2,1,0,5,4,8,3,7,6]) (![2,1,0,6,4,3,8,7,5]) (by decide) (by decide)

private theorem rp321659487 : Reached p321659487 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p326154⟩ : Frame 6) (rp321)) (by decide)

private def p326514 : Perm (Fin 6) := mkPerm (![2,1,5,4,0,3]) (![4,1,0,5,3,2]) (by decide) (by decide)

private def p321659847 : Perm (Fin 9) := mkPerm (![2,1,0,5,4,8,7,3,6]) (![2,1,0,7,4,3,8,6,5]) (by decide) (by decide)

private theorem rp321659847 : Reached p321659847 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p326514⟩ : Frame 6) (rp321)) (by decide)

private def p362154 : Perm (Fin 6) := mkPerm (![2,5,1,0,4,3]) (![3,2,0,5,4,1]) (by decide) (by decide)

private def p321695487 : Perm (Fin 9) := mkPerm (![2,1,0,5,8,4,3,7,6]) (![2,1,0,6,5,3,8,7,4]) (by decide) (by decide)

private theorem rp321695487 : Reached p321695487 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p362154⟩ : Frame 6) (rp321)) (by decide)

private def p362514 : Perm (Fin 6) := mkPerm (![2,5,1,4,0,3]) (![4,2,0,5,3,1]) (by decide) (by decide)

private def p321695847 : Perm (Fin 9) := mkPerm (![2,1,0,5,8,4,7,3,6]) (![2,1,0,7,5,3,8,6,4]) (by decide) (by decide)

private theorem rp321695847 : Reached p321695847 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p362514⟩ : Frame 6) (rp321)) (by decide)

private def p321754986 : Perm (Fin 9) := mkPerm (![2,1,0,6,4,3,8,7,5]) (![2,1,0,5,4,8,3,7,6]) (by decide) (by decide)

private def p426153 : Perm (Fin 6) := mkPerm (![3,1,5,0,4,2]) (![3,1,5,0,4,2]) (by decide) (by decide)

private def p321759486 : Perm (Fin 9) := mkPerm (![2,1,0,6,4,8,3,7,5]) (![2,1,0,6,4,8,3,7,5]) (by decide) (by decide)

private theorem rp321759486 : Reached p321759486 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p426153⟩ : Frame 6) (rp321)) (by decide)

private def p426513 : Perm (Fin 6) := mkPerm (![3,1,5,4,0,2]) (![4,1,5,0,3,2]) (by decide) (by decide)

private def p321759846 : Perm (Fin 9) := mkPerm (![2,1,0,6,4,8,7,3,5]) (![2,1,0,7,4,8,3,6,5]) (by decide) (by decide)

private theorem rp321759846 : Reached p321759846 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p426513⟩ : Frame 6) (rp321)) (by decide)

private def p321764985 : Perm (Fin 9) := mkPerm (![2,1,0,6,5,3,8,7,4]) (![2,1,0,5,8,4,3,7,6]) (by decide) (by decide)

private def p436152 : Perm (Fin 6) := mkPerm (![3,2,5,0,4,1]) (![3,5,1,0,4,2]) (by decide) (by decide)

private def p321769485 : Perm (Fin 9) := mkPerm (![2,1,0,6,5,8,3,7,4]) (![2,1,0,6,8,4,3,7,5]) (by decide) (by decide)

private theorem rp321769485 : Reached p321769485 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p436152⟩ : Frame 6) (rp321)) (by decide)

private def p436512 : Perm (Fin 6) := mkPerm (![3,2,5,4,0,1]) (![4,5,1,0,3,2]) (by decide) (by decide)

private def p321769845 : Perm (Fin 9) := mkPerm (![2,1,0,6,5,8,7,3,4]) (![2,1,0,7,8,4,3,6,5]) (by decide) (by decide)

private theorem rp321769845 : Reached p321769845 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p436512⟩ : Frame 6) (rp321)) (by decide)

private def p321795486 : Perm (Fin 9) := mkPerm (![2,1,0,6,8,4,3,7,5]) (![2,1,0,6,5,8,3,7,4]) (by decide) (by decide)

private def p462513 : Perm (Fin 6) := mkPerm (![3,5,1,4,0,2]) (![4,2,5,0,3,1]) (by decide) (by decide)

private def p321795846 : Perm (Fin 9) := mkPerm (![2,1,0,6,8,4,7,3,5]) (![2,1,0,7,5,8,3,6,4]) (by decide) (by decide)

private theorem rp321795846 : Reached p321795846 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p462513⟩ : Frame 6) (rp321)) (by decide)

private def p463152 : Perm (Fin 6) := mkPerm (![3,5,2,0,4,1]) (![3,5,2,0,4,1]) (by decide) (by decide)

private def p321796485 : Perm (Fin 9) := mkPerm (![2,1,0,6,8,5,3,7,4]) (![2,1,0,6,8,5,3,7,4]) (by decide) (by decide)

private theorem rp321796485 : Reached p321796485 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p463152⟩ : Frame 6) (rp321)) (by decide)

private def p463512 : Perm (Fin 6) := mkPerm (![3,5,2,4,0,1]) (![4,5,2,0,3,1]) (by decide) (by decide)

private def p321796845 : Perm (Fin 9) := mkPerm (![2,1,0,6,8,5,7,3,4]) (![2,1,0,7,8,5,3,6,4]) (by decide) (by decide)

private theorem rp321796845 : Reached p321796845 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p463512⟩ : Frame 6) (rp321)) (by decide)

private def p321854976 : Perm (Fin 9) := mkPerm (![2,1,0,7,4,3,8,6,5]) (![2,1,0,5,4,8,7,3,6]) (by decide) (by decide)

private def p321859476 : Perm (Fin 9) := mkPerm (![2,1,0,7,4,8,3,6,5]) (![2,1,0,6,4,8,7,3,5]) (by decide) (by decide)

private def p526413 : Perm (Fin 6) := mkPerm (![4,1,5,3,0,2]) (![4,1,5,3,0,2]) (by decide) (by decide)

private def p321859746 : Perm (Fin 9) := mkPerm (![2,1,0,7,4,8,6,3,5]) (![2,1,0,7,4,8,6,3,5]) (by decide) (by decide)

private theorem rp321859746 : Reached p321859746 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p526413⟩ : Frame 6) (rp321)) (by decide)

private def p321864975 : Perm (Fin 9) := mkPerm (![2,1,0,7,5,3,8,6,4]) (![2,1,0,5,8,4,7,3,6]) (by decide) (by decide)

private def p321869475 : Perm (Fin 9) := mkPerm (![2,1,0,7,5,8,3,6,4]) (![2,1,0,6,8,4,7,3,5]) (by decide) (by decide)

private def p536412 : Perm (Fin 6) := mkPerm (![4,2,5,3,0,1]) (![4,5,1,3,0,2]) (by decide) (by decide)

private def p321869745 : Perm (Fin 9) := mkPerm (![2,1,0,7,5,8,6,3,4]) (![2,1,0,7,8,4,6,3,5]) (by decide) (by decide)

private theorem rp321869745 : Reached p321869745 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p536412⟩ : Frame 6) (rp321)) (by decide)

private def p321895476 : Perm (Fin 9) := mkPerm (![2,1,0,7,8,4,3,6,5]) (![2,1,0,6,5,8,7,3,4]) (by decide) (by decide)

private def p321895746 : Perm (Fin 9) := mkPerm (![2,1,0,7,8,4,6,3,5]) (![2,1,0,7,5,8,6,3,4]) (by decide) (by decide)

private def p321896475 : Perm (Fin 9) := mkPerm (![2,1,0,7,8,5,3,6,4]) (![2,1,0,6,8,5,7,3,4]) (by decide) (by decide)

private def p563412 : Perm (Fin 6) := mkPerm (![4,5,2,3,0,1]) (![4,5,2,3,0,1]) (by decide) (by decide)

private def p321896745 : Perm (Fin 9) := mkPerm (![2,1,0,7,8,5,6,3,4]) (![2,1,0,7,8,5,6,3,4]) (by decide) (by decide)

private theorem rp321896745 : Reached p321896745 := rename (Reached.enclose (⟨⟨0,by decide⟩,⟨0,by decide⟩,p563412⟩ : Frame 6) (rp321)) (by decide)

private def p326154987 : Perm (Fin 9) := mkPerm (![2,1,5,0,4,3,8,7,6]) (![3,1,0,5,4,2,8,7,6]) (by decide) (by decide)

private def p326159487 : Perm (Fin 9) := mkPerm (![2,1,5,0,4,8,3,7,6]) (![3,1,0,6,4,2,8,7,5]) (by decide) (by decide)

private theorem rp326159487 : Reached p326159487 := .tiles ⟨2,4,6,by decide⟩ ⟨fun x => decide (x=(3,0) ∨ x=(4,2)),![((3,0),0),((3,0),1),((3,1),0),((2,2),0),((4,0),0),((5,1),0),((4,1),0),((4,2),0),((4,2),1)],by decide,by decide⟩

private def p326159847 : Perm (Fin 9) := mkPerm (![2,1,5,0,4,8,7,3,6]) (![3,1,0,7,4,2,8,6,5]) (by decide) (by decide)

private theorem rp326159847 : Reached p326159847 := .tiles ⟨2,4,7,by decide⟩ ⟨fun x => decide (x=(3,0) ∨ x=(5,1)),![((3,0),0),((3,0),1),((3,1),0),((2,2),0),((4,0),0),((5,1),0),((5,1),1),((4,1),0),((4,2),0)],by decide,by decide⟩

private def p326514987 : Perm (Fin 9) := mkPerm (![2,1,5,4,0,3,8,7,6]) (![4,1,0,5,3,2,8,7,6]) (by decide) (by decide)

private def p621843975 : Perm (Fin 9) := mkPerm (![5,1,0,7,3,2,8,6,4]) (![2,1,5,4,8,0,7,3,6]) (by decide) (by decide)

private theorem rp621843975 : Reached p621843975 := .tiles ⟨3,7,8,by decide⟩ ⟨fun x => decide (x=(0,1) ∨ x=(0,2)),![((1,1),0),((0,1),0),((0,1),1),((1,2),0),((0,2),0),((0,2),1),((3,0),0),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p326591847 : Perm (Fin 9) := mkPerm (![2,1,5,4,8,0,7,3,6]) (![5,1,0,7,3,2,8,6,4]) (by decide) (by decide)

private theorem rp326591847 : Reached p326591847 := rename (Reached.transpose (rp621843975)) (by decide)

private def p421695387 : Perm (Fin 9) := mkPerm (![3,1,0,5,8,4,2,7,6]) (![2,1,6,0,5,3,8,7,4]) (by decide) (by decide)

private theorem rp421695387 : Reached p421695387 := .tiles ⟨3,5,6,by decide⟩ ⟨fun x => decide (x=(0,1) ∨ x=(2,2)),![((1,1),0),((0,1),0),((0,1),1),((1,2),0),((3,0),0),((2,1),0),((2,0),0),((2,2),0),((2,2),1)],by decide,by decide⟩

private def p327164985 : Perm (Fin 9) := mkPerm (![2,1,6,0,5,3,8,7,4]) (![3,1,0,5,8,4,2,7,6]) (by decide) (by decide)

private theorem rp327164985 : Reached p327164985 := rename (Reached.transpose (rp421695387)) (by decide)

private def p327169845 : Perm (Fin 9) := mkPerm (![2,1,6,0,5,8,7,3,4]) (![3,1,0,7,8,4,2,6,5]) (by decide) (by decide)

private theorem rp327169845 : Reached p327169845 := .tiles ⟨2,4,7,by decide⟩ ⟨fun x => decide (x=(3,0) ∨ x=(5,1)),![((3,0),0),((3,0),1),((3,1),0),((2,2),0),((4,0),0),((5,1),0),((5,1),1),((4,1),0),((4,1),1)],by decide,by decide⟩

private def p421769385 : Perm (Fin 9) := mkPerm (![3,1,0,6,5,8,2,7,4]) (![2,1,6,0,8,4,3,7,5]) (by decide) (by decide)

private theorem rp421769385 : Reached p421769385 := .tiles ⟨5,7,8,by decide⟩ ⟨fun x => decide (x=(0,0) ∨ x=(1,1)),![((1,0),0),((0,0),0),((0,0),1),((1,1),0),((1,1),1),((1,2),0),((0,2),0),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p327195486 : Perm (Fin 9) := mkPerm (![2,1,6,0,8,4,3,7,5]) (![3,1,0,6,5,8,2,7,4]) (by decide) (by decide)

private theorem rp327195486 : Reached p327195486 := rename (Reached.transpose (rp421769385)) (by decide)

private def p327514986 : Perm (Fin 9) := mkPerm (![2,1,6,4,0,3,8,7,5]) (![4,1,0,5,3,8,2,7,6]) (by decide) (by decide)

private def p521849376 : Perm (Fin 9) := mkPerm (![4,1,0,7,3,8,2,6,5]) (![2,1,6,4,0,8,7,3,5]) (by decide) (by decide)

private theorem rp521849376 : Reached p521849376 := .tiles ⟨0,4,6,by decide⟩ ⟨fun x => decide (x=(2,2) ∨ x=(4,2)),![((3,1),0),((2,2),0),((2,2),1),((5,0),0),((4,0),0),((5,1),0),((4,1),0),((4,2),0),((4,2),1)],by decide,by decide⟩

private def p327519846 : Perm (Fin 9) := mkPerm (![2,1,6,4,0,8,7,3,5]) (![4,1,0,7,3,8,2,6,5]) (by decide) (by decide)

private theorem rp327519846 : Reached p327519846 := rename (Reached.transpose (rp521849376)) (by decide)

private def p521794386 : Perm (Fin 9) := mkPerm (![4,1,0,6,8,3,2,7,5]) (![2,1,6,5,0,8,3,7,4]) (by decide) (by decide)

private theorem rp521794386 : Reached p521794386 := .tiles ⟨4,7,8,by decide⟩ ⟨fun x => decide (x=(0,0) ∨ x=(0,2)),![((1,0),0),((0,0),0),((0,0),1),((1,1),0),((1,2),0),((0,2),0),((0,2),1),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p327619485 : Perm (Fin 9) := mkPerm (![2,1,6,5,0,8,3,7,4]) (![4,1,0,6,8,3,2,7,5]) (by decide) (by decide)

private theorem rp327619485 : Reached p327619485 := rename (Reached.transpose (rp521794386)) (by decide)

private def p783491265 : Perm (Fin 9) := mkPerm (![6,7,2,3,8,0,1,5,4]) (![5,6,2,3,8,7,0,1,4]) (by decide) (by decide)

private theorem rp783491265 : Reached p783491265 := .tiles ⟨0,2,5,by decide⟩ ⟨fun x => decide (x=(4,2)),![((5,0),0),((5,0),1),((4,0),0),((4,0),1),((5,1),0),((4,1),0),((4,1),1),((4,2),0),((4,2),1)],by decide,by decide⟩

private def p327619845 : Perm (Fin 9) := mkPerm (![2,1,6,5,0,8,7,3,4]) (![4,1,0,7,8,3,2,6,5]) (by decide) (by decide)

private theorem rp327619845 : Reached p327619845 := rename (Reached.reflect (rp783491265)) (by decide)

private def p327691845 : Perm (Fin 9) := mkPerm (![2,1,6,5,8,0,7,3,4]) (![5,1,0,7,8,3,2,6,4]) (by decide) (by decide)

private theorem rp327691845 : Reached p327691845 := .tiles ⟨4,6,7,by decide⟩ ⟨fun x => decide (x=(1,0) ∨ x=(1,1)),![((1,0),0),((1,0),1),((1,1),0),((1,1),1),((1,2),0),((0,2),0),((2,1),0),((2,0),0),((2,0),1)],by decide,by decide⟩

private def p2143 : Perm (Fin 4) := mkPerm (![1,0,3,2]) (![1,0,3,2]) (by decide) (by decide)

private theorem rp2143 : Reached p2143 := rename .pairs (by decide)

private def p32145 : Perm (Fin 5) := mkPerm (![2,1,0,3,4]) (![2,1,0,3,4]) (by decide) (by decide)

private def p327698145 : Perm (Fin 9) := mkPerm (![2,1,6,5,8,7,0,3,4]) (![6,1,0,7,8,3,2,5,4]) (by decide) (by decide)

private theorem rp327698145 : Reached p327698145 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨5,by decide⟩,p32145⟩ : Frame 5) (rp2143)) (by decide)

private def p3142 : Perm (Fin 4) := mkPerm (![2,0,3,1]) (![1,3,0,2]) (by decide) (by decide)

private theorem rp3142 : Reached p3142 := .spiral (η:=p3142) (by unfold Classes39.Spiral.forbidden; decide) ⟨![0,1,2,3],by decide,by decide⟩ ⟨![(3,1),(4,1),(5,1),(4,0)],by decide,by decide⟩

private def p327968145 : Perm (Fin 9) := mkPerm (![2,1,6,8,5,7,0,3,4]) (![6,1,0,7,8,4,2,5,3]) (by decide) (by decide)

private theorem rp327968145 : Reached p327968145 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨5,by decide⟩,p32145⟩ : Frame 5) (Reached.reflect (rp3142))) (by decide)

private def p32415 : Perm (Fin 5) := mkPerm (![2,1,3,0,4]) (![3,1,0,2,4]) (by decide) (by decide)

private def p328195476 : Perm (Fin 9) := mkPerm (![2,1,7,0,8,4,3,6,5]) (![3,1,0,6,5,8,7,2,4]) (by decide) (by decide)

private theorem rp328195476 : Reached p328195476 := rename (Reached.enclose (⟨⟨5,by decide⟩,⟨3,by decide⟩,p32415⟩ : Frame 5) (rp2143)) (by decide)

private def p328195746 : Perm (Fin 9) := mkPerm (![2,1,7,0,8,4,6,3,5]) (![3,1,0,7,5,8,6,2,4]) (by decide) (by decide)

private theorem rp328195746 : Reached p328195746 := rename (Reached.enclose (⟨⟨5,by decide⟩,⟨3,by decide⟩,p32415⟩ : Frame 5) (Reached.reflect (rp3142))) (by decide)

private def p328196475 : Perm (Fin 9) := mkPerm (![2,1,7,0,8,5,3,6,4]) (![3,1,0,6,8,5,7,2,4]) (by decide) (by decide)

private theorem rp328196475 : Reached p328196475 := rename (Reached.enclose (⟨⟨5,by decide⟩,⟨3,by decide⟩,p32415⟩ : Frame 5) (rp3142)) (by decide)

private def p328196745 : Perm (Fin 9) := mkPerm (![2,1,7,0,8,5,6,3,4]) (![3,1,0,7,8,5,6,2,4]) (by decide) (by decide)

private theorem rp328196745 : Reached p328196745 := rename (Reached.enclose (⟨⟨5,by decide⟩,⟨3,by decide⟩,p32415⟩ : Frame 5) (Reached.reflect (rp2143))) (by decide)

private def p431695287 : Perm (Fin 9) := mkPerm (![3,2,0,5,8,4,1,7,6]) (![2,6,1,0,5,3,8,7,4]) (by decide) (by decide)

private theorem rp431695287 : Reached p431695287 := .tiles ⟨3,5,6,by decide⟩ ⟨fun x => decide (x=(1,1) ∨ x=(2,2)),![((1,1),0),((1,1),1),((0,1),0),((1,2),0),((3,0),0),((2,1),0),((2,0),0),((2,2),0),((2,2),1)],by decide,by decide⟩

private def p328514976 : Perm (Fin 9) := mkPerm (![2,1,7,4,0,3,8,6,5]) (![4,1,0,5,3,8,7,2,6]) (by decide) (by decide)

private theorem rp328514976 : Reached p328514976 := rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp431695287))))) (by decide)

private def p521749836 : Perm (Fin 9) := mkPerm (![4,1,0,6,3,8,7,2,5]) (![2,1,7,4,0,8,3,6,5]) (by decide) (by decide)

private theorem rp521749836 : Reached p521749836 := .tiles ⟨0,4,7,by decide⟩ ⟨fun x => decide (x=(2,2) ∨ x=(5,1)),![((3,1),0),((2,2),0),((2,2),1),((5,0),0),((4,0),0),((5,1),0),((5,1),1),((4,1),0),((4,2),0)],by decide,by decide⟩

private def p328519476 : Perm (Fin 9) := mkPerm (![2,1,7,4,0,8,3,6,5]) (![4,1,0,6,3,8,7,2,5]) (by decide) (by decide)

private theorem rp328519476 : Reached p328519476 := rename (Reached.transpose (rp521749836)) (by decide)

private def p328697145 : Perm (Fin 9) := mkPerm (![2,1,7,5,8,6,0,3,4]) (![6,1,0,7,8,3,5,2,4]) (by decide) (by decide)

private theorem rp328697145 : Reached p328697145 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨5,by decide⟩,p32145⟩ : Frame 5) (rp3142)) (by decide)

private def p32451 : Perm (Fin 5) := mkPerm (![2,1,3,4,0]) (![4,1,0,2,3]) (by decide) (by decide)

private def p328915476 : Perm (Fin 9) := mkPerm (![2,1,7,8,0,4,3,6,5]) (![4,1,0,6,5,8,7,2,3]) (by decide) (by decide)

private theorem rp328915476 : Reached p328915476 := rename (Reached.enclose (⟨⟨5,by decide⟩,⟨3,by decide⟩,p32451⟩ : Frame 5) (rp2143)) (by decide)

private def p328915746 : Perm (Fin 9) := mkPerm (![2,1,7,8,0,4,6,3,5]) (![4,1,0,7,5,8,6,2,3]) (by decide) (by decide)

private theorem rp328915746 : Reached p328915746 := rename (Reached.enclose (⟨⟨5,by decide⟩,⟨3,by decide⟩,p32451⟩ : Frame 5) (Reached.reflect (rp3142))) (by decide)

private def p328916475 : Perm (Fin 9) := mkPerm (![2,1,7,8,0,5,3,6,4]) (![4,1,0,6,8,5,7,2,3]) (by decide) (by decide)

private theorem rp328916475 : Reached p328916475 := rename (Reached.enclose (⟨⟨5,by decide⟩,⟨3,by decide⟩,p32451⟩ : Frame 5) (rp3142)) (by decide)

private def p328916745 : Perm (Fin 9) := mkPerm (![2,1,7,8,0,5,6,3,4]) (![4,1,0,7,8,5,6,2,3]) (by decide) (by decide)

private theorem rp328916745 : Reached p328916745 := rename (Reached.enclose (⟨⟨5,by decide⟩,⟨3,by decide⟩,p32451⟩ : Frame 5) (Reached.reflect (rp2143))) (by decide)

private def p621759834 : Perm (Fin 9) := mkPerm (![5,1,0,6,4,8,7,2,3]) (![2,1,7,8,4,0,3,6,5]) (by decide) (by decide)

private theorem rp621759834 : Reached p621759834 := .tiles ⟨0,4,7,by decide⟩ ⟨fun x => decide (x=(2,2) ∨ x=(5,1)),![((3,1),0),((2,2),0),((2,2),1),((5,0),0),((4,0),0),((5,1),0),((5,1),1),((4,1),0),((4,1),1)],by decide,by decide⟩

private def p328951476 : Perm (Fin 9) := mkPerm (![2,1,7,8,4,0,3,6,5]) (![5,1,0,6,4,8,7,2,3]) (by decide) (by decide)

private theorem rp328951476 : Reached p328951476 := rename (Reached.transpose (rp621759834)) (by decide)

private def p328967145 : Perm (Fin 9) := mkPerm (![2,1,7,8,5,6,0,3,4]) (![6,1,0,7,8,4,5,2,3]) (by decide) (by decide)

private theorem rp328967145 : Reached p328967145 := rename (Reached.enclose (⟨⟨2,by decide⟩,⟨5,by decide⟩,p32145⟩ : Frame 5) (Reached.reflect (rp2143))) (by decide)

private def p362154987 : Perm (Fin 9) := mkPerm (![2,5,1,0,4,3,8,7,6]) (![3,2,0,5,4,1,8,7,6]) (by decide) (by decide)

private def p362159487 : Perm (Fin 9) := mkPerm (![2,5,1,0,4,8,3,7,6]) (![3,2,0,6,4,1,8,7,5]) (by decide) (by decide)

private def p362159847 : Perm (Fin 9) := mkPerm (![2,5,1,0,4,8,7,3,6]) (![3,2,0,7,4,1,8,6,5]) (by decide) (by decide)

private theorem rp362159847 : Reached p362159847 := .tiles ⟨1,4,7,by decide⟩ ⟨fun x => decide (x=(2,2) ∨ x=(5,1)),![((3,0),0),((3,1),0),((2,2),0),((2,2),1),((4,0),0),((5,1),0),((5,1),1),((4,1),0),((4,2),0)],by decide,by decide⟩

private def p362514987 : Perm (Fin 9) := mkPerm (![2,5,1,4,0,3,8,7,6]) (![4,2,0,5,3,1,8,7,6]) (by decide) (by decide)

private def p362915487 : Perm (Fin 9) := mkPerm (![2,5,1,8,0,4,3,7,6]) (![4,2,0,6,5,1,8,7,3]) (by decide) (by decide)

private def p372164985 : Perm (Fin 9) := mkPerm (![2,6,1,0,5,3,8,7,4]) (![3,2,0,5,8,4,1,7,6]) (by decide) (by decide)

private def p372169845 : Perm (Fin 9) := mkPerm (![2,6,1,0,5,8,7,3,4]) (![3,2,0,7,8,4,1,6,5]) (by decide) (by decide)

private theorem rp372169845 : Reached p372169845 := .tiles ⟨1,4,7,by decide⟩ ⟨fun x => decide (x=(2,2) ∨ x=(5,1)),![((3,0),0),((3,1),0),((2,2),0),((2,2),1),((4,0),0),((5,1),0),((5,1),1),((4,1),0),((4,1),1)],by decide,by decide⟩

private def p431769285 : Perm (Fin 9) := mkPerm (![3,2,0,6,5,8,1,7,4]) (![2,6,1,0,8,4,3,7,5]) (by decide) (by decide)

private theorem rp431769285 : Reached p431769285 := .tiles ⟨5,7,8,by decide⟩ ⟨fun x => decide (x=(1,0) ∨ x=(1,1)),![((1,0),0),((1,0),1),((0,0),0),((1,1),0),((1,1),1),((1,2),0),((0,2),0),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p372195486 : Perm (Fin 9) := mkPerm (![2,6,1,0,8,4,3,7,5]) (![3,2,0,6,5,8,1,7,4]) (by decide) (by decide)

private theorem rp372195486 : Reached p372195486 := rename (Reached.transpose (rp431769285)) (by decide)

private def p34215 : Perm (Fin 5) := mkPerm (![2,3,1,0,4]) (![3,2,0,1,4]) (by decide) (by decide)

private def p382195476 : Perm (Fin 9) := mkPerm (![2,7,1,0,8,4,3,6,5]) (![3,2,0,6,5,8,7,1,4]) (by decide) (by decide)

private theorem rp382195476 : Reached p382195476 := rename (Reached.enclose (⟨⟨5,by decide⟩,⟨3,by decide⟩,p34215⟩ : Frame 5) (rp2143)) (by decide)

private def p382195746 : Perm (Fin 9) := mkPerm (![2,7,1,0,8,4,6,3,5]) (![3,2,0,7,5,8,6,1,4]) (by decide) (by decide)

private theorem rp382195746 : Reached p382195746 := rename (Reached.enclose (⟨⟨5,by decide⟩,⟨3,by decide⟩,p34215⟩ : Frame 5) (Reached.reflect (rp3142))) (by decide)

private def p382196475 : Perm (Fin 9) := mkPerm (![2,7,1,0,8,5,3,6,4]) (![3,2,0,6,8,5,7,1,4]) (by decide) (by decide)

private theorem rp382196475 : Reached p382196475 := rename (Reached.enclose (⟨⟨5,by decide⟩,⟨3,by decide⟩,p34215⟩ : Frame 5) (rp3142)) (by decide)

private def p382196745 : Perm (Fin 9) := mkPerm (![2,7,1,0,8,5,6,3,4]) (![3,2,0,7,8,5,6,1,4]) (by decide) (by decide)

private theorem rp382196745 : Reached p382196745 := rename (Reached.enclose (⟨⟨5,by decide⟩,⟨3,by decide⟩,p34215⟩ : Frame 5) (Reached.reflect (rp2143))) (by decide)

private def p34251 : Perm (Fin 5) := mkPerm (![2,3,1,4,0]) (![4,2,0,1,3]) (by decide) (by decide)

private def p382915476 : Perm (Fin 9) := mkPerm (![2,7,1,8,0,4,3,6,5]) (![4,2,0,6,5,8,7,1,3]) (by decide) (by decide)

private theorem rp382915476 : Reached p382915476 := rename (Reached.enclose (⟨⟨5,by decide⟩,⟨3,by decide⟩,p34251⟩ : Frame 5) (rp2143)) (by decide)

private def p382915746 : Perm (Fin 9) := mkPerm (![2,7,1,8,0,4,6,3,5]) (![4,2,0,7,5,8,6,1,3]) (by decide) (by decide)

private theorem rp382915746 : Reached p382915746 := rename (Reached.enclose (⟨⟨5,by decide⟩,⟨3,by decide⟩,p34251⟩ : Frame 5) (Reached.reflect (rp3142))) (by decide)

private def p382916475 : Perm (Fin 9) := mkPerm (![2,7,1,8,0,5,3,6,4]) (![4,2,0,6,8,5,7,1,3]) (by decide) (by decide)

private theorem rp382916475 : Reached p382916475 := rename (Reached.enclose (⟨⟨5,by decide⟩,⟨3,by decide⟩,p34251⟩ : Frame 5) (rp3142)) (by decide)

private def p382916745 : Perm (Fin 9) := mkPerm (![2,7,1,8,0,5,6,3,4]) (![4,2,0,7,8,5,6,1,3]) (by decide) (by decide)

private theorem rp382916745 : Reached p382916745 := rename (Reached.enclose (⟨⟨5,by decide⟩,⟨3,by decide⟩,p34251⟩ : Frame 5) (Reached.reflect (rp2143))) (by decide)

private def p389215476 : Perm (Fin 9) := mkPerm (![2,7,8,1,0,4,3,6,5]) (![4,3,0,6,5,8,7,1,2]) (by decide) (by decide)

private def p389215746 : Perm (Fin 9) := mkPerm (![2,7,8,1,0,4,6,3,5]) (![4,3,0,7,5,8,6,1,2]) (by decide) (by decide)

private def p389216475 : Perm (Fin 9) := mkPerm (![2,7,8,1,0,5,3,6,4]) (![4,3,0,6,8,5,7,1,2]) (by decide) (by decide)

private def p389216745 : Perm (Fin 9) := mkPerm (![2,7,8,1,0,5,6,3,4]) (![4,3,0,7,8,5,6,1,2]) (by decide) (by decide)

private def p421653987 : Perm (Fin 9) := mkPerm (![3,1,0,5,4,2,8,7,6]) (![2,1,5,0,4,3,8,7,6]) (by decide) (by decide)

private def p421753986 : Perm (Fin 9) := mkPerm (![3,1,0,6,4,2,8,7,5]) (![2,1,5,0,4,8,3,7,6]) (by decide) (by decide)

private def p421769835 : Perm (Fin 9) := mkPerm (![3,1,0,6,5,8,7,2,4]) (![2,1,7,0,8,4,3,6,5]) (by decide) (by decide)

private def p421796835 : Perm (Fin 9) := mkPerm (![3,1,0,6,8,5,7,2,4]) (![2,1,7,0,8,5,3,6,4]) (by decide) (by decide)

private def p421853976 : Perm (Fin 9) := mkPerm (![3,1,0,7,4,2,8,6,5]) (![2,1,5,0,4,8,7,3,6]) (by decide) (by decide)

private def p421869735 : Perm (Fin 9) := mkPerm (![3,1,0,7,5,8,6,2,4]) (![2,1,7,0,8,4,6,3,5]) (by decide) (by decide)

private def p421895376 : Perm (Fin 9) := mkPerm (![3,1,0,7,8,4,2,6,5]) (![2,1,6,0,5,8,7,3,4]) (by decide) (by decide)

private def p421896735 : Perm (Fin 9) := mkPerm (![3,1,0,7,8,5,6,2,4]) (![2,1,7,0,8,5,6,3,4]) (by decide) (by decide)

private def p426153987 : Perm (Fin 9) := mkPerm (![3,1,5,0,4,2,8,7,6]) (![3,1,5,0,4,2,8,7,6]) (by decide) (by decide)

private def p426513987 : Perm (Fin 9) := mkPerm (![3,1,5,4,0,2,8,7,6]) (![4,1,5,0,3,2,8,7,6]) (by decide) (by decide)

private def p426519387 : Perm (Fin 9) := mkPerm (![3,1,5,4,0,8,2,7,6]) (![4,1,6,0,3,2,8,7,5]) (by decide) (by decide)

private def p426519837 : Perm (Fin 9) := mkPerm (![3,1,5,4,0,8,7,2,6]) (![4,1,7,0,3,2,8,6,5]) (by decide) (by decide)

private def p427613985 : Perm (Fin 9) := mkPerm (![3,1,6,5,0,2,8,7,4]) (![4,1,5,0,8,3,2,7,6]) (by decide) (by decide)

private def p437619285 : Perm (Fin 9) := mkPerm (![3,2,6,5,0,8,1,7,4]) (![4,6,1,0,8,3,2,7,5]) (by decide) (by decide)

private theorem rp437619285 : Reached p437619285 := .tiles ⟨5,7,8,by decide⟩ ⟨fun x => decide (x=(1,0) ∨ x=(1,1)),![((1,0),0),((1,0),1),((1,1),0),((1,1),1),((0,1),0),((1,2),0),((0,2),0),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p427619835 : Perm (Fin 9) := mkPerm (![3,1,6,5,0,8,7,2,4]) (![4,1,7,0,8,3,2,6,5]) (by decide) (by decide)

private theorem rp427619835 : Reached p427619835 := rename (Reached.reflect (Reached.transpose (Reached.reflect (rp437619285)))) (by decide)

private def p427698135 : Perm (Fin 9) := mkPerm (![3,1,6,5,8,7,0,2,4]) (![6,1,7,0,8,3,2,5,4]) (by decide) (by decide)

private def p427968135 : Perm (Fin 9) := mkPerm (![3,1,6,8,5,7,0,2,4]) (![6,1,7,0,8,4,2,5,3]) (by decide) (by decide)

private def p428697135 : Perm (Fin 9) := mkPerm (![3,1,7,5,8,6,0,2,4]) (![6,1,7,0,8,3,5,2,4]) (by decide) (by decide)

private def p428967135 : Perm (Fin 9) := mkPerm (![3,1,7,8,5,6,0,2,4]) (![6,1,7,0,8,4,5,2,3]) (by decide) (by decide)

private def p431652987 : Perm (Fin 9) := mkPerm (![3,2,0,5,4,1,8,7,6]) (![2,5,1,0,4,3,8,7,6]) (by decide) (by decide)

private def p431752986 : Perm (Fin 9) := mkPerm (![3,2,0,6,4,1,8,7,5]) (![2,5,1,0,4,8,3,7,6]) (by decide) (by decide)

private def p431769825 : Perm (Fin 9) := mkPerm (![3,2,0,6,5,8,7,1,4]) (![2,7,1,0,8,4,3,6,5]) (by decide) (by decide)

private def p431796825 : Perm (Fin 9) := mkPerm (![3,2,0,6,8,5,7,1,4]) (![2,7,1,0,8,5,3,6,4]) (by decide) (by decide)

private def p431852976 : Perm (Fin 9) := mkPerm (![3,2,0,7,4,1,8,6,5]) (![2,5,1,0,4,8,7,3,6]) (by decide) (by decide)

private def p431869725 : Perm (Fin 9) := mkPerm (![3,2,0,7,5,8,6,1,4]) (![2,7,1,0,8,4,6,3,5]) (by decide) (by decide)

private def p431895276 : Perm (Fin 9) := mkPerm (![3,2,0,7,8,4,1,6,5]) (![2,6,1,0,5,8,7,3,4]) (by decide) (by decide)

private def p431896725 : Perm (Fin 9) := mkPerm (![3,2,0,7,8,5,6,1,4]) (![2,7,1,0,8,5,6,3,4]) (by decide) (by decide)

private def p436152987 : Perm (Fin 9) := mkPerm (![3,2,5,0,4,1,8,7,6]) (![3,5,1,0,4,2,8,7,6]) (by decide) (by decide)

private def p436195287 : Perm (Fin 9) := mkPerm (![3,2,5,0,8,4,1,7,6]) (![3,6,1,0,5,2,8,7,4]) (by decide) (by decide)

private def p436512987 : Perm (Fin 9) := mkPerm (![3,2,5,4,0,1,8,7,6]) (![4,5,1,0,3,2,8,7,6]) (by decide) (by decide)

private def p436519287 : Perm (Fin 9) := mkPerm (![3,2,5,4,0,8,1,7,6]) (![4,6,1,0,3,2,8,7,5]) (by decide) (by decide)

private def p436519827 : Perm (Fin 9) := mkPerm (![3,2,5,4,0,8,7,1,6]) (![4,7,1,0,3,2,8,6,5]) (by decide) (by decide)

private def p436591287 : Perm (Fin 9) := mkPerm (![3,2,5,4,8,0,1,7,6]) (![5,6,1,0,3,2,8,7,4]) (by decide) (by decide)

private def p436591827 : Perm (Fin 9) := mkPerm (![3,2,5,4,8,0,7,1,6]) (![5,7,1,0,3,2,8,6,4]) (by decide) (by decide)

private def p436598127 : Perm (Fin 9) := mkPerm (![3,2,5,4,8,7,0,1,6]) (![6,7,1,0,3,2,8,5,4]) (by decide) (by decide)

private def p436951287 : Perm (Fin 9) := mkPerm (![3,2,5,8,4,0,1,7,6]) (![5,6,1,0,4,2,8,7,3]) (by decide) (by decide)

private def p437162985 : Perm (Fin 9) := mkPerm (![3,2,6,0,5,1,8,7,4]) (![3,5,1,0,8,4,2,7,6]) (by decide) (by decide)

private def p437512986 : Perm (Fin 9) := mkPerm (![3,2,6,4,0,1,8,7,5]) (![4,5,1,0,3,8,2,7,6]) (by decide) (by decide)

private def p437612985 : Perm (Fin 9) := mkPerm (![3,2,6,5,0,1,8,7,4]) (![4,5,1,0,8,3,2,7,6]) (by decide) (by decide)

private def p437691285 : Perm (Fin 9) := mkPerm (![3,2,6,5,8,0,1,7,4]) (![5,6,1,0,8,3,2,7,4]) (by decide) (by decide)

private theorem rp437691285 : Reached p437691285 := .tiles ⟨4,7,8,by decide⟩ ⟨fun x => decide (x=(1,0) ∨ x=(1,1)),![((1,0),0),((1,0),1),((1,1),0),((1,1),1),((1,2),0),((0,2),0),((0,2),1),((2,1),0),((2,0),0)],by decide,by decide⟩

private def p437698125 : Perm (Fin 9) := mkPerm (![3,2,6,5,8,7,0,1,4]) (![6,7,1,0,8,3,2,5,4]) (by decide) (by decide)

private def p437968125 : Perm (Fin 9) := mkPerm (![3,2,6,8,5,7,0,1,4]) (![6,7,1,0,8,4,2,5,3]) (by decide) (by decide)

private def p438512976 : Perm (Fin 9) := mkPerm (![3,2,7,4,0,1,8,6,5]) (![4,5,1,0,3,8,7,2,6]) (by decide) (by decide)

private def p438697125 : Perm (Fin 9) := mkPerm (![3,2,7,5,8,6,0,1,4]) (![6,7,1,0,8,3,5,2,4]) (by decide) (by decide)

private def p438916725 : Perm (Fin 9) := mkPerm (![3,2,7,8,0,5,6,1,4]) (![4,7,1,0,8,5,6,2,3]) (by decide) (by decide)

private def p438951276 : Perm (Fin 9) := mkPerm (![3,2,7,8,4,0,1,6,5]) (![5,6,1,0,4,8,7,2,3]) (by decide) (by decide)

private theorem rp438951276 : Reached p438951276 := .tiles ⟨2,4,5,by decide⟩ ⟨fun x => decide (x=(1,1) ∨ x=(2,2)),![((1,1),0),((1,1),1),((3,0),0),((3,0),1),((2,1),0),((2,0),0),((2,0),1),((2,2),0),((2,2),1)],by decide,by decide⟩

private def p438957126 : Perm (Fin 9) := mkPerm (![3,2,7,8,4,6,0,1,5]) (![6,7,1,0,4,8,5,2,3]) (by decide) (by decide)

private def p438967125 : Perm (Fin 9) := mkPerm (![3,2,7,8,5,6,0,1,4]) (![6,7,1,0,8,4,5,2,3]) (by decide) (by decide)

private def p462153987 : Perm (Fin 9) := mkPerm (![3,5,1,0,4,2,8,7,6]) (![3,2,5,0,4,1,8,7,6]) (by decide) (by decide)

private def p462195387 : Perm (Fin 9) := mkPerm (![3,5,1,0,8,4,2,7,6]) (![3,2,6,0,5,1,8,7,4]) (by decide) (by decide)

private def p462513987 : Perm (Fin 9) := mkPerm (![3,5,1,4,0,2,8,7,6]) (![4,2,5,0,3,1,8,7,6]) (by decide) (by decide)

private def p463152987 : Perm (Fin 9) := mkPerm (![3,5,2,0,4,1,8,7,6]) (![3,5,2,0,4,1,8,7,6]) (by decide) (by decide)

private def p463512987 : Perm (Fin 9) := mkPerm (![3,5,2,4,0,1,8,7,6]) (![4,5,2,0,3,1,8,7,6]) (by decide) (by decide)

private def p463519287 : Perm (Fin 9) := mkPerm (![3,5,2,4,0,8,1,7,6]) (![4,6,2,0,3,1,8,7,5]) (by decide) (by decide)

private def p463519827 : Perm (Fin 9) := mkPerm (![3,5,2,4,0,8,7,1,6]) (![4,7,2,0,3,1,8,6,5]) (by decide) (by decide)

private def p463591287 : Perm (Fin 9) := mkPerm (![3,5,2,4,8,0,1,7,6]) (![5,6,2,0,3,1,8,7,4]) (by decide) (by decide)

private def p463591827 : Perm (Fin 9) := mkPerm (![3,5,2,4,8,0,7,1,6]) (![5,7,2,0,3,1,8,6,4]) (by decide) (by decide)

private def p463598127 : Perm (Fin 9) := mkPerm (![3,5,2,4,8,7,0,1,6]) (![6,7,2,0,3,1,8,5,4]) (by decide) (by decide)

private def p472163985 : Perm (Fin 9) := mkPerm (![3,6,1,0,5,2,8,7,4]) (![3,2,5,0,8,4,1,7,6]) (by decide) (by decide)

private def p489216735 : Perm (Fin 9) := mkPerm (![3,7,8,1,0,5,6,2,4]) (![4,3,7,0,8,5,6,1,2]) (by decide) (by decide)

private def p489267135 : Perm (Fin 9) := mkPerm (![3,7,8,1,5,6,0,2,4]) (![6,3,7,0,8,4,5,1,2]) (by decide) (by decide)

private def p489351276 : Perm (Fin 9) := mkPerm (![3,7,8,2,4,0,1,6,5]) (![5,6,3,0,4,8,7,1,2]) (by decide) (by decide)

private def p521643987 : Perm (Fin 9) := mkPerm (![4,1,0,5,3,2,8,7,6]) (![2,1,5,4,0,3,8,7,6]) (by decide) (by decide)

private def p521649387 : Perm (Fin 9) := mkPerm (![4,1,0,5,3,8,2,7,6]) (![2,1,6,4,0,3,8,7,5]) (by decide) (by decide)

private def p521649837 : Perm (Fin 9) := mkPerm (![4,1,0,5,3,8,7,2,6]) (![2,1,7,4,0,3,8,6,5]) (by decide) (by decide)

private def p521769834 : Perm (Fin 9) := mkPerm (![4,1,0,6,5,8,7,2,3]) (![2,1,7,8,0,4,3,6,5]) (by decide) (by decide)

private def p521796834 : Perm (Fin 9) := mkPerm (![4,1,0,6,8,5,7,2,3]) (![2,1,7,8,0,5,3,6,4]) (by decide) (by decide)

private def p521869734 : Perm (Fin 9) := mkPerm (![4,1,0,7,5,8,6,2,3]) (![2,1,7,8,0,4,6,3,5]) (by decide) (by decide)

private def p521894376 : Perm (Fin 9) := mkPerm (![4,1,0,7,8,3,2,6,5]) (![2,1,6,5,0,8,7,3,4]) (by decide) (by decide)

private def p521896734 : Perm (Fin 9) := mkPerm (![4,1,0,7,8,5,6,2,3]) (![2,1,7,8,0,5,6,3,4]) (by decide) (by decide)

private def p526143987 : Perm (Fin 9) := mkPerm (![4,1,5,0,3,2,8,7,6]) (![3,1,5,4,0,2,8,7,6]) (by decide) (by decide)

private def p526194387 : Perm (Fin 9) := mkPerm (![4,1,5,0,8,3,2,7,6]) (![3,1,6,5,0,2,8,7,4]) (by decide) (by decide)

private def p526413987 : Perm (Fin 9) := mkPerm (![4,1,5,3,0,2,8,7,6]) (![4,1,5,3,0,2,8,7,6]) (by decide) (by decide)

private def p527143986 : Perm (Fin 9) := mkPerm (![4,1,6,0,3,2,8,7,5]) (![3,1,5,4,0,8,2,7,6]) (by decide) (by decide)

private def p527619834 : Perm (Fin 9) := mkPerm (![4,1,6,5,0,8,7,2,3]) (![4,1,7,8,0,3,2,6,5]) (by decide) (by decide)

private def p527698134 : Perm (Fin 9) := mkPerm (![4,1,6,5,8,7,0,2,3]) (![6,1,7,8,0,3,2,5,4]) (by decide) (by decide)

private def p527968134 : Perm (Fin 9) := mkPerm (![4,1,6,8,5,7,0,2,3]) (![6,1,7,8,0,4,2,5,3]) (by decide) (by decide)

private def p528143976 : Perm (Fin 9) := mkPerm (![4,1,7,0,3,2,8,6,5]) (![3,1,5,4,0,8,7,2,6]) (by decide) (by decide)

private def p528194376 : Perm (Fin 9) := mkPerm (![4,1,7,0,8,3,2,6,5]) (![3,1,6,5,0,8,7,2,4]) (by decide) (by decide)

private def p528697134 : Perm (Fin 9) := mkPerm (![4,1,7,5,8,6,0,2,3]) (![6,1,7,8,0,3,5,2,4]) (by decide) (by decide)

private def p528914376 : Perm (Fin 9) := mkPerm (![4,1,7,8,0,3,2,6,5]) (![4,1,6,5,0,8,7,2,3]) (by decide) (by decide)

private def p528967134 : Perm (Fin 9) := mkPerm (![4,1,7,8,5,6,0,2,3]) (![6,1,7,8,0,4,5,2,3]) (by decide) (by decide)

private def p531642987 : Perm (Fin 9) := mkPerm (![4,2,0,5,3,1,8,7,6]) (![2,5,1,4,0,3,8,7,6]) (by decide) (by decide)

private def p531762984 : Perm (Fin 9) := mkPerm (![4,2,0,6,5,1,8,7,3]) (![2,5,1,8,0,4,3,7,6]) (by decide) (by decide)

private def p531769824 : Perm (Fin 9) := mkPerm (![4,2,0,6,5,8,7,1,3]) (![2,7,1,8,0,4,3,6,5]) (by decide) (by decide)

private def p531796824 : Perm (Fin 9) := mkPerm (![4,2,0,6,8,5,7,1,3]) (![2,7,1,8,0,5,3,6,4]) (by decide) (by decide)

private def p531869724 : Perm (Fin 9) := mkPerm (![4,2,0,7,5,8,6,1,3]) (![2,7,1,8,0,4,6,3,5]) (by decide) (by decide)

private def p531896724 : Perm (Fin 9) := mkPerm (![4,2,0,7,8,5,6,1,3]) (![2,7,1,8,0,5,6,3,4]) (by decide) (by decide)

private def p536142987 : Perm (Fin 9) := mkPerm (![4,2,5,0,3,1,8,7,6]) (![3,5,1,4,0,2,8,7,6]) (by decide) (by decide)

private def p536412987 : Perm (Fin 9) := mkPerm (![4,2,5,3,0,1,8,7,6]) (![4,5,1,3,0,2,8,7,6]) (by decide) (by decide)

private def p536419287 : Perm (Fin 9) := mkPerm (![4,2,5,3,0,8,1,7,6]) (![4,6,1,3,0,2,8,7,5]) (by decide) (by decide)

private def p536419827 : Perm (Fin 9) := mkPerm (![4,2,5,3,0,8,7,1,6]) (![4,7,1,3,0,2,8,6,5]) (by decide) (by decide)

private def p536491287 : Perm (Fin 9) := mkPerm (![4,2,5,3,8,0,1,7,6]) (![5,6,1,3,0,2,8,7,4]) (by decide) (by decide)

private def p536491827 : Perm (Fin 9) := mkPerm (![4,2,5,3,8,0,7,1,6]) (![5,7,1,3,0,2,8,6,4]) (by decide) (by decide)

private def p536498127 : Perm (Fin 9) := mkPerm (![4,2,5,3,8,7,0,1,6]) (![6,7,1,3,0,2,8,5,4]) (by decide) (by decide)

private def p537612984 : Perm (Fin 9) := mkPerm (![4,2,6,5,0,1,8,7,3]) (![4,5,1,8,0,3,2,7,6]) (by decide) (by decide)

private def p537698124 : Perm (Fin 9) := mkPerm (![4,2,6,5,8,7,0,1,3]) (![6,7,1,8,0,3,2,5,4]) (by decide) (by decide)

private def p537968124 : Perm (Fin 9) := mkPerm (![4,2,6,8,5,7,0,1,3]) (![6,7,1,8,0,4,2,5,3]) (by decide) (by decide)

private def p538697124 : Perm (Fin 9) := mkPerm (![4,2,7,5,8,6,0,1,3]) (![6,7,1,8,0,3,5,2,4]) (by decide) (by decide)

private def p538916724 : Perm (Fin 9) := mkPerm (![4,2,7,8,0,5,6,1,3]) (![4,7,1,8,0,5,6,2,3]) (by decide) (by decide)

private def p538967124 : Perm (Fin 9) := mkPerm (![4,2,7,8,5,6,0,1,3]) (![6,7,1,8,0,4,5,2,3]) (by decide) (by decide)

private def p541769823 : Perm (Fin 9) := mkPerm (![4,3,0,6,5,8,7,1,2]) (![2,7,8,1,0,4,3,6,5]) (by decide) (by decide)

private def p541796823 : Perm (Fin 9) := mkPerm (![4,3,0,6,8,5,7,1,2]) (![2,7,8,1,0,5,3,6,4]) (by decide) (by decide)

private def p541869723 : Perm (Fin 9) := mkPerm (![4,3,0,7,5,8,6,1,2]) (![2,7,8,1,0,4,6,3,5]) (by decide) (by decide)

private def p541896723 : Perm (Fin 9) := mkPerm (![4,3,0,7,8,5,6,1,2]) (![2,7,8,1,0,5,6,3,4]) (by decide) (by decide)

private def p547612983 : Perm (Fin 9) := mkPerm (![4,3,6,5,0,1,8,7,2]) (![4,5,8,1,0,3,2,7,6]) (by decide) (by decide)

private def p547619283 : Perm (Fin 9) := mkPerm (![4,3,6,5,0,8,1,7,2]) (![4,6,8,1,0,3,2,7,5]) (by decide) (by decide)

private def p547619823 : Perm (Fin 9) := mkPerm (![4,3,6,5,0,8,7,1,2]) (![4,7,8,1,0,3,2,6,5]) (by decide) (by decide)

private def p547691283 : Perm (Fin 9) := mkPerm (![4,3,6,5,8,0,1,7,2]) (![5,6,8,1,0,3,2,7,4]) (by decide) (by decide)

private def p547691823 : Perm (Fin 9) := mkPerm (![4,3,6,5,8,0,7,1,2]) (![5,7,8,1,0,3,2,6,4]) (by decide) (by decide)

private def p547698123 : Perm (Fin 9) := mkPerm (![4,3,6,5,8,7,0,1,2]) (![6,7,8,1,0,3,2,5,4]) (by decide) (by decide)

private def p547968123 : Perm (Fin 9) := mkPerm (![4,3,6,8,5,7,0,1,2]) (![6,7,8,1,0,4,2,5,3]) (by decide) (by decide)

private def p548196723 : Perm (Fin 9) := mkPerm (![4,3,7,0,8,5,6,1,2]) (![3,7,8,1,0,5,6,2,4]) (by decide) (by decide)

private def p548697123 : Perm (Fin 9) := mkPerm (![4,3,7,5,8,6,0,1,2]) (![6,7,8,1,0,3,5,2,4]) (by decide) (by decide)

private def p548916723 : Perm (Fin 9) := mkPerm (![4,3,7,8,0,5,6,1,2]) (![4,7,8,1,0,5,6,2,3]) (by decide) (by decide)

private def p548961273 : Perm (Fin 9) := mkPerm (![4,3,7,8,5,0,1,6,2]) (![5,6,8,1,0,4,7,2,3]) (by decide) (by decide)

private def p548961723 : Perm (Fin 9) := mkPerm (![4,3,7,8,5,0,6,1,2]) (![5,7,8,1,0,4,6,2,3]) (by decide) (by decide)

private def p548967123 : Perm (Fin 9) := mkPerm (![4,3,7,8,5,6,0,1,2]) (![6,7,8,1,0,4,5,2,3]) (by decide) (by decide)

private def p562143987 : Perm (Fin 9) := mkPerm (![4,5,1,0,3,2,8,7,6]) (![3,2,5,4,0,1,8,7,6]) (by decide) (by decide)

private def p562149387 : Perm (Fin 9) := mkPerm (![4,5,1,0,3,8,2,7,6]) (![3,2,6,4,0,1,8,7,5]) (by decide) (by decide)

private def p562149837 : Perm (Fin 9) := mkPerm (![4,5,1,0,3,8,7,2,6]) (![3,2,7,4,0,1,8,6,5]) (by decide) (by decide)

private def p562194387 : Perm (Fin 9) := mkPerm (![4,5,1,0,8,3,2,7,6]) (![3,2,6,5,0,1,8,7,4]) (by decide) (by decide)

private def p562413987 : Perm (Fin 9) := mkPerm (![4,5,1,3,0,2,8,7,6]) (![4,2,5,3,0,1,8,7,6]) (by decide) (by decide)

private def p562914387 : Perm (Fin 9) := mkPerm (![4,5,1,8,0,3,2,7,6]) (![4,2,6,5,0,1,8,7,3]) (by decide) (by decide)

private def p563142987 : Perm (Fin 9) := mkPerm (![4,5,2,0,3,1,8,7,6]) (![3,5,2,4,0,1,8,7,6]) (by decide) (by decide)

private def p563412987 : Perm (Fin 9) := mkPerm (![4,5,2,3,0,1,8,7,6]) (![4,5,2,3,0,1,8,7,6]) (by decide) (by decide)

private def p563419287 : Perm (Fin 9) := mkPerm (![4,5,2,3,0,8,1,7,6]) (![4,6,2,3,0,1,8,7,5]) (by decide) (by decide)

private def p563419827 : Perm (Fin 9) := mkPerm (![4,5,2,3,0,8,7,1,6]) (![4,7,2,3,0,1,8,6,5]) (by decide) (by decide)

private def p563491287 : Perm (Fin 9) := mkPerm (![4,5,2,3,8,0,1,7,6]) (![5,6,2,3,0,1,8,7,4]) (by decide) (by decide)

private def p563491827 : Perm (Fin 9) := mkPerm (![4,5,2,3,8,0,7,1,6]) (![5,7,2,3,0,1,8,6,4]) (by decide) (by decide)

private def p563498127 : Perm (Fin 9) := mkPerm (![4,5,2,3,8,7,0,1,6]) (![6,7,2,3,0,1,8,5,4]) (by decide) (by decide)

private def p569214387 : Perm (Fin 9) := mkPerm (![4,5,8,1,0,3,2,7,6]) (![4,3,6,5,0,1,8,7,2]) (by decide) (by decide)

private def p569241387 : Perm (Fin 9) := mkPerm (![4,5,8,1,3,0,2,7,6]) (![5,3,6,4,0,1,8,7,2]) (by decide) (by decide)

private def p569314287 : Perm (Fin 9) := mkPerm (![4,5,8,2,0,3,1,7,6]) (![4,6,3,5,0,1,8,7,2]) (by decide) (by decide)

private def p569341287 : Perm (Fin 9) := mkPerm (![4,5,8,2,3,0,1,7,6]) (![5,6,3,4,0,1,8,7,2]) (by decide) (by decide)

private def p572143986 : Perm (Fin 9) := mkPerm (![4,6,1,0,3,2,8,7,5]) (![3,2,5,4,0,8,1,7,6]) (by decide) (by decide)

private def p572194386 : Perm (Fin 9) := mkPerm (![4,6,1,0,8,3,2,7,5]) (![3,2,6,5,0,8,1,7,4]) (by decide) (by decide)

private def p572413986 : Perm (Fin 9) := mkPerm (![4,6,1,3,0,2,8,7,5]) (![4,2,5,3,0,8,1,7,6]) (by decide) (by decide)

private def p573142986 : Perm (Fin 9) := mkPerm (![4,6,2,0,3,1,8,7,5]) (![3,5,2,4,0,8,1,7,6]) (by decide) (by decide)

private def p573412986 : Perm (Fin 9) := mkPerm (![4,6,2,3,0,1,8,7,5]) (![4,5,2,3,0,8,1,7,6]) (by decide) (by decide)

private def p573498126 : Perm (Fin 9) := mkPerm (![4,6,2,3,8,7,0,1,5]) (![6,7,2,3,0,8,1,5,4]) (by decide) (by decide)

private def p574612983 : Perm (Fin 9) := mkPerm (![4,6,3,5,0,1,8,7,2]) (![4,5,8,2,0,3,1,7,6]) (by decide) (by decide)

private def p574619283 : Perm (Fin 9) := mkPerm (![4,6,3,5,0,8,1,7,2]) (![4,6,8,2,0,3,1,7,5]) (by decide) (by decide)

private def p574619823 : Perm (Fin 9) := mkPerm (![4,6,3,5,0,8,7,1,2]) (![4,7,8,2,0,3,1,6,5]) (by decide) (by decide)

private def p574691283 : Perm (Fin 9) := mkPerm (![4,6,3,5,8,0,1,7,2]) (![5,6,8,2,0,3,1,7,4]) (by decide) (by decide)

private def p574691823 : Perm (Fin 9) := mkPerm (![4,6,3,5,8,0,7,1,2]) (![5,7,8,2,0,3,1,6,4]) (by decide) (by decide)

private def p574698123 : Perm (Fin 9) := mkPerm (![4,6,3,5,8,7,0,1,2]) (![6,7,8,2,0,3,1,5,4]) (by decide) (by decide)

private def p574968123 : Perm (Fin 9) := mkPerm (![4,6,3,8,5,7,0,1,2]) (![6,7,8,2,0,4,1,5,3]) (by decide) (by decide)

private def p579214386 : Perm (Fin 9) := mkPerm (![4,6,8,1,0,3,2,7,5]) (![4,3,6,5,0,8,1,7,2]) (by decide) (by decide)

private def p579241386 : Perm (Fin 9) := mkPerm (![4,6,8,1,3,0,2,7,5]) (![5,3,6,4,0,8,1,7,2]) (by decide) (by decide)

private def p579314286 : Perm (Fin 9) := mkPerm (![4,6,8,2,0,3,1,7,5]) (![4,6,3,5,0,8,1,7,2]) (by decide) (by decide)

private def p579341286 : Perm (Fin 9) := mkPerm (![4,6,8,2,3,0,1,7,5]) (![5,6,3,4,0,8,1,7,2]) (by decide) (by decide)

private def p579348126 : Perm (Fin 9) := mkPerm (![4,6,8,2,3,7,0,1,5]) (![6,7,3,4,0,8,1,5,2]) (by decide) (by decide)

private def p579468123 : Perm (Fin 9) := mkPerm (![4,6,8,3,5,7,0,1,2]) (![6,7,8,3,0,4,1,5,2]) (by decide) (by decide)

private def p582143976 : Perm (Fin 9) := mkPerm (![4,7,1,0,3,2,8,6,5]) (![3,2,5,4,0,8,7,1,6]) (by decide) (by decide)

private def p582196734 : Perm (Fin 9) := mkPerm (![4,7,1,0,8,5,6,2,3]) (![3,2,7,8,0,5,6,1,4]) (by decide) (by decide)

private def p582413976 : Perm (Fin 9) := mkPerm (![4,7,1,3,0,2,8,6,5]) (![4,2,5,3,0,8,7,1,6]) (by decide) (by decide)

private def p582916734 : Perm (Fin 9) := mkPerm (![4,7,1,8,0,5,6,2,3]) (![4,2,7,8,0,5,6,1,3]) (by decide) (by decide)

private def p582967134 : Perm (Fin 9) := mkPerm (![4,7,1,8,5,6,0,2,3]) (![6,2,7,8,0,4,5,1,3]) (by decide) (by decide)

private def p583142976 : Perm (Fin 9) := mkPerm (![4,7,2,0,3,1,8,6,5]) (![3,5,2,4,0,8,7,1,6]) (by decide) (by decide)

private def p583412976 : Perm (Fin 9) := mkPerm (![4,7,2,3,0,1,8,6,5]) (![4,5,2,3,0,8,7,1,6]) (by decide) (by decide)

private def p583491276 : Perm (Fin 9) := mkPerm (![4,7,2,3,8,0,1,6,5]) (![5,6,2,3,0,8,7,1,4]) (by decide) (by decide)

private def p583967124 : Perm (Fin 9) := mkPerm (![4,7,2,8,5,6,0,1,3]) (![6,7,2,8,0,4,5,1,3]) (by decide) (by decide)

private def p584697123 : Perm (Fin 9) := mkPerm (![4,7,3,5,8,6,0,1,2]) (![6,7,8,2,0,3,5,1,4]) (by decide) (by decide)

private def p584916723 : Perm (Fin 9) := mkPerm (![4,7,3,8,0,5,6,1,2]) (![4,7,8,2,0,5,6,1,3]) (by decide) (by decide)

private def p584967123 : Perm (Fin 9) := mkPerm (![4,7,3,8,5,6,0,1,2]) (![6,7,8,2,0,4,5,1,3]) (by decide) (by decide)

private def p589214376 : Perm (Fin 9) := mkPerm (![4,7,8,1,0,3,2,6,5]) (![4,3,6,5,0,8,7,1,2]) (by decide) (by decide)

private def p589216734 : Perm (Fin 9) := mkPerm (![4,7,8,1,0,5,6,2,3]) (![4,3,7,8,0,5,6,1,2]) (by decide) (by decide)

private def p589241376 : Perm (Fin 9) := mkPerm (![4,7,8,1,3,0,2,6,5]) (![5,3,6,4,0,8,7,1,2]) (by decide) (by decide)

private def p589261734 : Perm (Fin 9) := mkPerm (![4,7,8,1,5,0,6,2,3]) (![5,3,7,8,0,4,6,1,2]) (by decide) (by decide)

private def p589314276 : Perm (Fin 9) := mkPerm (![4,7,8,2,0,3,1,6,5]) (![4,6,3,5,0,8,7,1,2]) (by decide) (by decide)

private def p589316724 : Perm (Fin 9) := mkPerm (![4,7,8,2,0,5,6,1,3]) (![4,7,3,8,0,5,6,1,2]) (by decide) (by decide)

private def p589341276 : Perm (Fin 9) := mkPerm (![4,7,8,2,3,0,1,6,5]) (![5,6,3,4,0,8,7,1,2]) (by decide) (by decide)

private def p589361274 : Perm (Fin 9) := mkPerm (![4,7,8,2,5,0,1,6,3]) (![5,6,3,8,0,4,7,1,2]) (by decide) (by decide)

private def p589461273 : Perm (Fin 9) := mkPerm (![4,7,8,3,5,0,1,6,2]) (![5,6,8,3,0,4,7,1,2]) (by decide) (by decide)

private def p589461723 : Perm (Fin 9) := mkPerm (![4,7,8,3,5,0,6,1,2]) (![5,7,8,3,0,4,6,1,2]) (by decide) (by decide)

private def p589467123 : Perm (Fin 9) := mkPerm (![4,7,8,3,5,6,0,1,2]) (![6,7,8,3,0,4,5,1,2]) (by decide) (by decide)

private def p621894375 : Perm (Fin 9) := mkPerm (![5,1,0,7,8,3,2,6,4]) (![2,1,6,5,8,0,7,3,4]) (by decide) (by decide)

private def p638947125 : Perm (Fin 9) := mkPerm (![5,2,7,8,3,6,0,1,4]) (![6,7,1,4,8,0,5,2,3]) (by decide) (by decide)

private def p647512983 : Perm (Fin 9) := mkPerm (![5,3,6,4,0,1,8,7,2]) (![4,5,8,1,3,0,2,7,6]) (by decide) (by decide)

private def p647519283 : Perm (Fin 9) := mkPerm (![5,3,6,4,0,8,1,7,2]) (![4,6,8,1,3,0,2,7,5]) (by decide) (by decide)

private def p647519823 : Perm (Fin 9) := mkPerm (![5,3,6,4,0,8,7,1,2]) (![4,7,8,1,3,0,2,6,5]) (by decide) (by decide)

private def p647591283 : Perm (Fin 9) := mkPerm (![5,3,6,4,8,0,1,7,2]) (![5,6,8,1,3,0,2,7,4]) (by decide) (by decide)

private def p647591823 : Perm (Fin 9) := mkPerm (![5,3,6,4,8,0,7,1,2]) (![5,7,8,1,3,0,2,6,4]) (by decide) (by decide)

private def p647598123 : Perm (Fin 9) := mkPerm (![5,3,6,4,8,7,0,1,2]) (![6,7,8,1,3,0,2,5,4]) (by decide) (by decide)

private def p647958123 : Perm (Fin 9) := mkPerm (![5,3,6,8,4,7,0,1,2]) (![6,7,8,1,4,0,2,5,3]) (by decide) (by decide)

private def p648597123 : Perm (Fin 9) := mkPerm (![5,3,7,4,8,6,0,1,2]) (![6,7,8,1,3,0,5,2,4]) (by decide) (by decide)

private def p648915723 : Perm (Fin 9) := mkPerm (![5,3,7,8,0,4,6,1,2]) (![4,7,8,1,5,0,6,2,3]) (by decide) (by decide)

private def p648957123 : Perm (Fin 9) := mkPerm (![5,3,7,8,4,6,0,1,2]) (![6,7,8,1,4,0,5,2,3]) (by decide) (by decide)

private def p672143985 : Perm (Fin 9) := mkPerm (![5,6,1,0,3,2,8,7,4]) (![3,2,5,4,8,0,1,7,6]) (by decide) (by decide)

private def p672153984 : Perm (Fin 9) := mkPerm (![5,6,1,0,4,2,8,7,3]) (![3,2,5,8,4,0,1,7,6]) (by decide) (by decide)

private def p672159834 : Perm (Fin 9) := mkPerm (![5,6,1,0,4,8,7,2,3]) (![3,2,7,8,4,0,1,6,5]) (by decide) (by decide)

private def p672194385 : Perm (Fin 9) := mkPerm (![5,6,1,0,8,3,2,7,4]) (![3,2,6,5,8,0,1,7,4]) (by decide) (by decide)

private def p672413985 : Perm (Fin 9) := mkPerm (![5,6,1,3,0,2,8,7,4]) (![4,2,5,3,8,0,1,7,6]) (by decide) (by decide)

private def p672598134 : Perm (Fin 9) := mkPerm (![5,6,1,4,8,7,0,2,3]) (![6,2,7,8,3,0,1,5,4]) (by decide) (by decide)

private def p673142985 : Perm (Fin 9) := mkPerm (![5,6,2,0,3,1,8,7,4]) (![3,5,2,4,8,0,1,7,6]) (by decide) (by decide)

private def p673412985 : Perm (Fin 9) := mkPerm (![5,6,2,3,0,1,8,7,4]) (![4,5,2,3,8,0,1,7,6]) (by decide) (by decide)

private def p673419825 : Perm (Fin 9) := mkPerm (![5,6,2,3,0,8,7,1,4]) (![4,7,2,3,8,0,1,6,5]) (by decide) (by decide)

private def p673491825 : Perm (Fin 9) := mkPerm (![5,6,2,3,8,0,7,1,4]) (![5,7,2,3,8,0,1,6,4]) (by decide) (by decide)

private def p673498125 : Perm (Fin 9) := mkPerm (![5,6,2,3,8,7,0,1,4]) (![6,7,2,3,8,0,1,5,4]) (by decide) (by decide)

private def p673598124 : Perm (Fin 9) := mkPerm (![5,6,2,4,8,7,0,1,3]) (![6,7,2,8,3,0,1,5,4]) (by decide) (by decide)

private def p673948125 : Perm (Fin 9) := mkPerm (![5,6,2,8,3,7,0,1,4]) (![6,7,2,4,8,0,1,5,3]) (by decide) (by decide)

private def p674159823 : Perm (Fin 9) := mkPerm (![5,6,3,0,4,8,7,1,2]) (![3,7,8,2,4,0,1,6,5]) (by decide) (by decide)

private def p674512983 : Perm (Fin 9) := mkPerm (![5,6,3,4,0,1,8,7,2]) (![4,5,8,2,3,0,1,7,6]) (by decide) (by decide)

private def p674519283 : Perm (Fin 9) := mkPerm (![5,6,3,4,0,8,1,7,2]) (![4,6,8,2,3,0,1,7,5]) (by decide) (by decide)

private def p674519823 : Perm (Fin 9) := mkPerm (![5,6,3,4,0,8,7,1,2]) (![4,7,8,2,3,0,1,6,5]) (by decide) (by decide)

private def p674591283 : Perm (Fin 9) := mkPerm (![5,6,3,4,8,0,1,7,2]) (![5,6,8,2,3,0,1,7,4]) (by decide) (by decide)

private def p674591823 : Perm (Fin 9) := mkPerm (![5,6,3,4,8,0,7,1,2]) (![5,7,8,2,3,0,1,6,4]) (by decide) (by decide)

private def p674598123 : Perm (Fin 9) := mkPerm (![5,6,3,4,8,7,0,1,2]) (![6,7,8,2,3,0,1,5,4]) (by decide) (by decide)

private def p674915823 : Perm (Fin 9) := mkPerm (![5,6,3,8,0,4,7,1,2]) (![4,7,8,2,5,0,1,6,3]) (by decide) (by decide)

private def p674958123 : Perm (Fin 9) := mkPerm (![5,6,3,8,4,7,0,1,2]) (![6,7,8,2,4,0,1,5,3]) (by decide) (by decide)

private def p679214385 : Perm (Fin 9) := mkPerm (![5,6,8,1,0,3,2,7,4]) (![4,3,6,5,8,0,1,7,2]) (by decide) (by decide)

private def p679215834 : Perm (Fin 9) := mkPerm (![5,6,8,1,0,4,7,2,3]) (![4,3,7,8,5,0,1,6,2]) (by decide) (by decide)

private def p679241385 : Perm (Fin 9) := mkPerm (![5,6,8,1,3,0,2,7,4]) (![5,3,6,4,8,0,1,7,2]) (by decide) (by decide)

private def p679258134 : Perm (Fin 9) := mkPerm (![5,6,8,1,4,7,0,2,3]) (![6,3,7,8,4,0,1,5,2]) (by decide) (by decide)

private def p679314285 : Perm (Fin 9) := mkPerm (![5,6,8,2,0,3,1,7,4]) (![4,6,3,5,8,0,1,7,2]) (by decide) (by decide)

private def p679341285 : Perm (Fin 9) := mkPerm (![5,6,8,2,3,0,1,7,4]) (![5,6,3,4,8,0,1,7,2]) (by decide) (by decide)

private def p679341825 : Perm (Fin 9) := mkPerm (![5,6,8,2,3,0,7,1,4]) (![5,7,3,4,8,0,1,6,2]) (by decide) (by decide)

private def p679358124 : Perm (Fin 9) := mkPerm (![5,6,8,2,4,7,0,1,3]) (![6,7,3,8,4,0,1,5,2]) (by decide) (by decide)

private def p679415823 : Perm (Fin 9) := mkPerm (![5,6,8,3,0,4,7,1,2]) (![4,7,8,3,5,0,1,6,2]) (by decide) (by decide)

private def p679458123 : Perm (Fin 9) := mkPerm (![5,6,8,3,4,7,0,1,2]) (![6,7,8,3,4,0,1,5,2]) (by decide) (by decide)

private def p682143975 : Perm (Fin 9) := mkPerm (![5,7,1,0,3,2,8,6,4]) (![3,2,5,4,8,0,7,1,6]) (by decide) (by decide)

private def p682413975 : Perm (Fin 9) := mkPerm (![5,7,1,3,0,2,8,6,4]) (![4,2,5,3,8,0,7,1,6]) (by decide) (by decide)

private def p683142975 : Perm (Fin 9) := mkPerm (![5,7,2,0,3,1,8,6,4]) (![3,5,2,4,8,0,7,1,6]) (by decide) (by decide)

private def p683412975 : Perm (Fin 9) := mkPerm (![5,7,2,3,0,1,8,6,4]) (![4,5,2,3,8,0,7,1,6]) (by decide) (by decide)

private def p683491275 : Perm (Fin 9) := mkPerm (![5,7,2,3,8,0,1,6,4]) (![5,6,2,3,8,0,7,1,4]) (by decide) (by decide)

private def p683497125 : Perm (Fin 9) := mkPerm (![5,7,2,3,8,6,0,1,4]) (![6,7,2,3,8,0,5,1,4]) (by decide) (by decide)

private def p684591273 : Perm (Fin 9) := mkPerm (![5,7,3,4,8,0,1,6,2]) (![5,6,8,2,3,0,7,1,4]) (by decide) (by decide)

private def p684591723 : Perm (Fin 9) := mkPerm (![5,7,3,4,8,0,6,1,2]) (![5,7,8,2,3,0,6,1,4]) (by decide) (by decide)

private def p684597123 : Perm (Fin 9) := mkPerm (![5,7,3,4,8,6,0,1,2]) (![6,7,8,2,3,0,5,1,4]) (by decide) (by decide)

private def p684957123 : Perm (Fin 9) := mkPerm (![5,7,3,8,4,6,0,1,2]) (![6,7,8,2,4,0,5,1,3]) (by decide) (by decide)

private def p689214375 : Perm (Fin 9) := mkPerm (![5,7,8,1,0,3,2,6,4]) (![4,3,6,5,8,0,7,1,2]) (by decide) (by decide)

private def p689215734 : Perm (Fin 9) := mkPerm (![5,7,8,1,0,4,6,2,3]) (![4,3,7,8,5,0,6,1,2]) (by decide) (by decide)

private def p689241375 : Perm (Fin 9) := mkPerm (![5,7,8,1,3,0,2,6,4]) (![5,3,6,4,8,0,7,1,2]) (by decide) (by decide)

private def p689257134 : Perm (Fin 9) := mkPerm (![5,7,8,1,4,6,0,2,3]) (![6,3,7,8,4,0,5,1,2]) (by decide) (by decide)

private def p689314275 : Perm (Fin 9) := mkPerm (![5,7,8,2,0,3,1,6,4]) (![4,6,3,5,8,0,7,1,2]) (by decide) (by decide)

private def p689341275 : Perm (Fin 9) := mkPerm (![5,7,8,2,3,0,1,6,4]) (![5,6,3,4,8,0,7,1,2]) (by decide) (by decide)

private def p689341725 : Perm (Fin 9) := mkPerm (![5,7,8,2,3,0,6,1,4]) (![5,7,3,4,8,0,6,1,2]) (by decide) (by decide)

private def p689357124 : Perm (Fin 9) := mkPerm (![5,7,8,2,4,6,0,1,3]) (![6,7,3,8,4,0,5,1,2]) (by decide) (by decide)

private def p689415723 : Perm (Fin 9) := mkPerm (![5,7,8,3,0,4,6,1,2]) (![4,7,8,3,5,0,6,1,2]) (by decide) (by decide)

private def p689457123 : Perm (Fin 9) := mkPerm (![5,7,8,3,4,6,0,1,2]) (![6,7,8,3,4,0,5,1,2]) (by decide) (by decide)

private def p721894365 : Perm (Fin 9) := mkPerm (![6,1,0,7,8,3,2,5,4]) (![2,1,6,5,8,7,0,3,4]) (by decide) (by decide)

private def p721894635 : Perm (Fin 9) := mkPerm (![6,1,0,7,8,3,5,2,4]) (![2,1,7,5,8,6,0,3,4]) (by decide) (by decide)

private def p721895364 : Perm (Fin 9) := mkPerm (![6,1,0,7,8,4,2,5,3]) (![2,1,6,8,5,7,0,3,4]) (by decide) (by decide)

private def p721895634 : Perm (Fin 9) := mkPerm (![6,1,0,7,8,4,5,2,3]) (![2,1,7,8,5,6,0,3,4]) (by decide) (by decide)

private def p728194365 : Perm (Fin 9) := mkPerm (![6,1,7,0,8,3,2,5,4]) (![3,1,6,5,8,7,0,2,4]) (by decide) (by decide)

private def p728194635 : Perm (Fin 9) := mkPerm (![6,1,7,0,8,3,5,2,4]) (![3,1,7,5,8,6,0,2,4]) (by decide) (by decide)

private def p728195364 : Perm (Fin 9) := mkPerm (![6,1,7,0,8,4,2,5,3]) (![3,1,6,8,5,7,0,2,4]) (by decide) (by decide)

private def p728195634 : Perm (Fin 9) := mkPerm (![6,1,7,0,8,4,5,2,3]) (![3,1,7,8,5,6,0,2,4]) (by decide) (by decide)

private def p728914365 : Perm (Fin 9) := mkPerm (![6,1,7,8,0,3,2,5,4]) (![4,1,6,5,8,7,0,2,3]) (by decide) (by decide)

private def p728914635 : Perm (Fin 9) := mkPerm (![6,1,7,8,0,3,5,2,4]) (![4,1,7,5,8,6,0,2,3]) (by decide) (by decide)

private def p728915364 : Perm (Fin 9) := mkPerm (![6,1,7,8,0,4,2,5,3]) (![4,1,6,8,5,7,0,2,3]) (by decide) (by decide)

private def p728915634 : Perm (Fin 9) := mkPerm (![6,1,7,8,0,4,5,2,3]) (![4,1,7,8,5,6,0,2,3]) (by decide) (by decide)

private def p738915624 : Perm (Fin 9) := mkPerm (![6,2,7,8,0,4,5,1,3]) (![4,7,1,8,5,6,0,2,3]) (by decide) (by decide)

private def p738941265 : Perm (Fin 9) := mkPerm (![6,2,7,8,3,0,1,5,4]) (![5,6,1,4,8,7,0,2,3]) (by decide) (by decide)

private def p738946125 : Perm (Fin 9) := mkPerm (![6,2,7,8,3,5,0,1,4]) (![6,7,1,4,8,5,0,2,3]) (by decide) (by decide)

private def p748195623 : Perm (Fin 9) := mkPerm (![6,3,7,0,8,4,5,1,2]) (![3,7,8,1,5,6,0,2,4]) (by decide) (by decide)

private def p748596123 : Perm (Fin 9) := mkPerm (![6,3,7,4,8,5,0,1,2]) (![6,7,8,1,3,5,0,2,4]) (by decide) (by decide)

private def p748951263 : Perm (Fin 9) := mkPerm (![6,3,7,8,4,0,1,5,2]) (![5,6,8,1,4,7,0,2,3]) (by decide) (by decide)

private def p748951623 : Perm (Fin 9) := mkPerm (![6,3,7,8,4,0,5,1,2]) (![5,7,8,1,4,6,0,2,3]) (by decide) (by decide)

private def p748956123 : Perm (Fin 9) := mkPerm (![6,3,7,8,4,5,0,1,2]) (![6,7,8,1,4,5,0,2,3]) (by decide) (by decide)

private def p782143965 : Perm (Fin 9) := mkPerm (![6,7,1,0,3,2,8,5,4]) (![3,2,5,4,8,7,0,1,6]) (by decide) (by decide)

private def p782159634 : Perm (Fin 9) := mkPerm (![6,7,1,0,4,8,5,2,3]) (![3,2,7,8,4,6,0,1,5]) (by decide) (by decide)

private def p782194365 : Perm (Fin 9) := mkPerm (![6,7,1,0,8,3,2,5,4]) (![3,2,6,5,8,7,0,1,4]) (by decide) (by decide)

private def p782194635 : Perm (Fin 9) := mkPerm (![6,7,1,0,8,3,5,2,4]) (![3,2,7,5,8,6,0,1,4]) (by decide) (by decide)

private def p782195364 : Perm (Fin 9) := mkPerm (![6,7,1,0,8,4,2,5,3]) (![3,2,6,8,5,7,0,1,4]) (by decide) (by decide)

private def p782195634 : Perm (Fin 9) := mkPerm (![6,7,1,0,8,4,5,2,3]) (![3,2,7,8,5,6,0,1,4]) (by decide) (by decide)

private def p782413965 : Perm (Fin 9) := mkPerm (![6,7,1,3,0,2,8,5,4]) (![4,2,5,3,8,7,0,1,6]) (by decide) (by decide)

private def p782591634 : Perm (Fin 9) := mkPerm (![6,7,1,4,8,0,5,2,3]) (![5,2,7,8,3,6,0,1,4]) (by decide) (by decide)

private def p782596134 : Perm (Fin 9) := mkPerm (![6,7,1,4,8,5,0,2,3]) (![6,2,7,8,3,5,0,1,4]) (by decide) (by decide)

private def p782914365 : Perm (Fin 9) := mkPerm (![6,7,1,8,0,3,2,5,4]) (![4,2,6,5,8,7,0,1,3]) (by decide) (by decide)

private def p782914635 : Perm (Fin 9) := mkPerm (![6,7,1,8,0,3,5,2,4]) (![4,2,7,5,8,6,0,1,3]) (by decide) (by decide)

private def p782915364 : Perm (Fin 9) := mkPerm (![6,7,1,8,0,4,2,5,3]) (![4,2,6,8,5,7,0,1,3]) (by decide) (by decide)

private def p782915634 : Perm (Fin 9) := mkPerm (![6,7,1,8,0,4,5,2,3]) (![4,2,7,8,5,6,0,1,3]) (by decide) (by decide)

private def p783142965 : Perm (Fin 9) := mkPerm (![6,7,2,0,3,1,8,5,4]) (![3,5,2,4,8,7,0,1,6]) (by decide) (by decide)

private def p783412965 : Perm (Fin 9) := mkPerm (![6,7,2,3,0,1,8,5,4]) (![4,5,2,3,8,7,0,1,6]) (by decide) (by decide)

private def p783419265 : Perm (Fin 9) := mkPerm (![6,7,2,3,0,8,1,5,4]) (![4,6,2,3,8,7,0,1,5]) (by decide) (by decide)

private def p783491625 : Perm (Fin 9) := mkPerm (![6,7,2,3,8,0,5,1,4]) (![5,7,2,3,8,6,0,1,4]) (by decide) (by decide)

private def p783591264 : Perm (Fin 9) := mkPerm (![6,7,2,4,8,0,1,5,3]) (![5,6,2,8,3,7,0,1,4]) (by decide) (by decide)

private def p783596124 : Perm (Fin 9) := mkPerm (![6,7,2,4,8,5,0,1,3]) (![6,7,2,8,3,5,0,1,4]) (by decide) (by decide)

private def p783915624 : Perm (Fin 9) := mkPerm (![6,7,2,8,0,4,5,1,3]) (![4,7,2,8,5,6,0,1,3]) (by decide) (by decide)

private def p783941265 : Perm (Fin 9) := mkPerm (![6,7,2,8,3,0,1,5,4]) (![5,6,2,4,8,7,0,1,3]) (by decide) (by decide)

private def p783946125 : Perm (Fin 9) := mkPerm (![6,7,2,8,3,5,0,1,4]) (![6,7,2,4,8,5,0,1,3]) (by decide) (by decide)

private def p784519263 : Perm (Fin 9) := mkPerm (![6,7,3,4,0,8,1,5,2]) (![4,6,8,2,3,7,0,1,5]) (by decide) (by decide)

private def p784596123 : Perm (Fin 9) := mkPerm (![6,7,3,4,8,5,0,1,2]) (![6,7,8,2,3,5,0,1,4]) (by decide) (by decide)

private def p784951263 : Perm (Fin 9) := mkPerm (![6,7,3,8,4,0,1,5,2]) (![5,6,8,2,4,7,0,1,3]) (by decide) (by decide)

private def p784951623 : Perm (Fin 9) := mkPerm (![6,7,3,8,4,0,5,1,2]) (![5,7,8,2,4,6,0,1,3]) (by decide) (by decide)

private def p784956123 : Perm (Fin 9) := mkPerm (![6,7,3,8,4,5,0,1,2]) (![6,7,8,2,4,5,0,1,3]) (by decide) (by decide)

private def p789214365 : Perm (Fin 9) := mkPerm (![6,7,8,1,0,3,2,5,4]) (![4,3,6,5,8,7,0,1,2]) (by decide) (by decide)

private def p789214635 : Perm (Fin 9) := mkPerm (![6,7,8,1,0,3,5,2,4]) (![4,3,7,5,8,6,0,1,2]) (by decide) (by decide)

private def p789215364 : Perm (Fin 9) := mkPerm (![6,7,8,1,0,4,2,5,3]) (![4,3,6,8,5,7,0,1,2]) (by decide) (by decide)

private def p789215634 : Perm (Fin 9) := mkPerm (![6,7,8,1,0,4,5,2,3]) (![4,3,7,8,5,6,0,1,2]) (by decide) (by decide)

private def p789241365 : Perm (Fin 9) := mkPerm (![6,7,8,1,3,0,2,5,4]) (![5,3,6,4,8,7,0,1,2]) (by decide) (by decide)

private def p789241635 : Perm (Fin 9) := mkPerm (![6,7,8,1,3,0,5,2,4]) (![5,3,7,4,8,6,0,1,2]) (by decide) (by decide)

private def p789246135 : Perm (Fin 9) := mkPerm (![6,7,8,1,3,5,0,2,4]) (![6,3,7,4,8,5,0,1,2]) (by decide) (by decide)

private def p789251364 : Perm (Fin 9) := mkPerm (![6,7,8,1,4,0,2,5,3]) (![5,3,6,8,4,7,0,1,2]) (by decide) (by decide)

private def p789251634 : Perm (Fin 9) := mkPerm (![6,7,8,1,4,0,5,2,3]) (![5,3,7,8,4,6,0,1,2]) (by decide) (by decide)

private def p789256134 : Perm (Fin 9) := mkPerm (![6,7,8,1,4,5,0,2,3]) (![6,3,7,8,4,5,0,1,2]) (by decide) (by decide)

private def p789314265 : Perm (Fin 9) := mkPerm (![6,7,8,2,0,3,1,5,4]) (![4,6,3,5,8,7,0,1,2]) (by decide) (by decide)

private def p789314625 : Perm (Fin 9) := mkPerm (![6,7,8,2,0,3,5,1,4]) (![4,7,3,5,8,6,0,1,2]) (by decide) (by decide)

private def p789315264 : Perm (Fin 9) := mkPerm (![6,7,8,2,0,4,1,5,3]) (![4,6,3,8,5,7,0,1,2]) (by decide) (by decide)

private def p789315624 : Perm (Fin 9) := mkPerm (![6,7,8,2,0,4,5,1,3]) (![4,7,3,8,5,6,0,1,2]) (by decide) (by decide)

private def p789341265 : Perm (Fin 9) := mkPerm (![6,7,8,2,3,0,1,5,4]) (![5,6,3,4,8,7,0,1,2]) (by decide) (by decide)

private def p789341625 : Perm (Fin 9) := mkPerm (![6,7,8,2,3,0,5,1,4]) (![5,7,3,4,8,6,0,1,2]) (by decide) (by decide)

private def p789346125 : Perm (Fin 9) := mkPerm (![6,7,8,2,3,5,0,1,4]) (![6,7,3,4,8,5,0,1,2]) (by decide) (by decide)

private def p789351264 : Perm (Fin 9) := mkPerm (![6,7,8,2,4,0,1,5,3]) (![5,6,3,8,4,7,0,1,2]) (by decide) (by decide)

private def p789351624 : Perm (Fin 9) := mkPerm (![6,7,8,2,4,0,5,1,3]) (![5,7,3,8,4,6,0,1,2]) (by decide) (by decide)

private def p789356124 : Perm (Fin 9) := mkPerm (![6,7,8,2,4,5,0,1,3]) (![6,7,3,8,4,5,0,1,2]) (by decide) (by decide)

private def p789415263 : Perm (Fin 9) := mkPerm (![6,7,8,3,0,4,1,5,2]) (![4,6,8,3,5,7,0,1,2]) (by decide) (by decide)

private def p789415623 : Perm (Fin 9) := mkPerm (![6,7,8,3,0,4,5,1,2]) (![4,7,8,3,5,6,0,1,2]) (by decide) (by decide)

private def p789451263 : Perm (Fin 9) := mkPerm (![6,7,8,3,4,0,1,5,2]) (![5,6,8,3,4,7,0,1,2]) (by decide) (by decide)

private def p789451623 : Perm (Fin 9) := mkPerm (![6,7,8,3,4,0,5,1,2]) (![5,7,8,3,4,6,0,1,2]) (by decide) (by decide)

private def p789456123 : Perm (Fin 9) := mkPerm (![6,7,8,3,4,5,0,1,2]) (![6,7,8,3,4,5,0,1,2]) (by decide) (by decide)

private def table : List {p : Perm (Fin 9) // Reached p} := [
⟨p321654987,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp321654987))))) (by decide)⟩,
⟨p321659487,rename (rp321659487) (by decide)⟩,
⟨p321659847,rename (rp321659847) (by decide)⟩,
⟨p321695487,rename (rp321695487) (by decide)⟩,
⟨p321695847,rename (rp321695847) (by decide)⟩,
⟨p321754986,rename (Reached.transpose (rp321659487)) (by decide)⟩,
⟨p321759486,rename (Reached.transpose (rp321759486)) (by decide)⟩,
⟨p321759846,rename (rp321759846) (by decide)⟩,
⟨p321764985,rename (Reached.transpose (rp321695487)) (by decide)⟩,
⟨p321769485,rename (rp321769485) (by decide)⟩,
⟨p321769845,rename (rp321769845) (by decide)⟩,
⟨p321795486,rename (Reached.transpose (rp321769485)) (by decide)⟩,
⟨p321795846,rename (rp321795846) (by decide)⟩,
⟨p321796485,rename (Reached.transpose (rp321796485)) (by decide)⟩,
⟨p321796845,rename (rp321796845) (by decide)⟩,
⟨p321854976,rename (Reached.transpose (rp321659847)) (by decide)⟩,
⟨p321859476,rename (Reached.transpose (rp321759846)) (by decide)⟩,
⟨p321859746,rename (Reached.transpose (rp321859746)) (by decide)⟩,
⟨p321864975,rename (Reached.transpose (rp321695847)) (by decide)⟩,
⟨p321869475,rename (Reached.transpose (rp321795846)) (by decide)⟩,
⟨p321869745,rename (rp321869745) (by decide)⟩,
⟨p321895476,rename (Reached.transpose (rp321769845)) (by decide)⟩,
⟨p321895746,rename (Reached.transpose (rp321869745)) (by decide)⟩,
⟨p321896475,rename (Reached.transpose (rp321796845)) (by decide)⟩,
⟨p321896745,rename (Reached.transpose (rp321896745)) (by decide)⟩,
⟨p326154987,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp321659487))))) (by decide)⟩,
⟨p326159487,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp326159487))))) (by decide)⟩,
⟨p326159847,rename (rp326159847) (by decide)⟩,
⟨p326514987,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp321695487))))) (by decide)⟩,
⟨p326591847,rename (rp326591847) (by decide)⟩,
⟨p327164985,rename (rp327164985) (by decide)⟩,
⟨p327169845,rename (rp327169845) (by decide)⟩,
⟨p327195486,rename (rp327195486) (by decide)⟩,
⟨p327514986,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp327164985)))) (by decide)⟩,
⟨p327519846,rename (rp327519846) (by decide)⟩,
⟨p327619485,rename (rp327619485) (by decide)⟩,
⟨p327619845,rename (rp327619845) (by decide)⟩,
⟨p327691845,rename (rp327691845) (by decide)⟩,
⟨p327698145,rename (rp327698145) (by decide)⟩,
⟨p327968145,rename (rp327968145) (by decide)⟩,
⟨p328195476,rename (rp328195476) (by decide)⟩,
⟨p328195746,rename (rp328195746) (by decide)⟩,
⟨p328196475,rename (rp328196475) (by decide)⟩,
⟨p328196745,rename (rp328196745) (by decide)⟩,
⟨p328514976,rename (rp328514976) (by decide)⟩,
⟨p328519476,rename (rp328519476) (by decide)⟩,
⟨p328697145,rename (rp328697145) (by decide)⟩,
⟨p328915476,rename (rp328915476) (by decide)⟩,
⟨p328915746,rename (rp328915746) (by decide)⟩,
⟨p328916475,rename (rp328916475) (by decide)⟩,
⟨p328916745,rename (rp328916745) (by decide)⟩,
⟨p328951476,rename (rp328951476) (by decide)⟩,
⟨p328967145,rename (rp328967145) (by decide)⟩,
⟨p362154987,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp321659847))))) (by decide)⟩,
⟨p362159487,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp326159847))))) (by decide)⟩,
⟨p362159847,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp362159847))))) (by decide)⟩,
⟨p362514987,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp321695847))))) (by decide)⟩,
⟨p362915487,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp326591847))))) (by decide)⟩,
⟨p372164985,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp328514976)))) (by decide)⟩,
⟨p372169845,rename (rp372169845) (by decide)⟩,
⟨p372195486,rename (rp372195486) (by decide)⟩,
⟨p382195476,rename (rp382195476) (by decide)⟩,
⟨p382195746,rename (rp382195746) (by decide)⟩,
⟨p382196475,rename (rp382196475) (by decide)⟩,
⟨p382196745,rename (rp382196745) (by decide)⟩,
⟨p382915476,rename (rp382915476) (by decide)⟩,
⟨p382915746,rename (rp382915746) (by decide)⟩,
⟨p382916475,rename (rp382916475) (by decide)⟩,
⟨p382916745,rename (rp382916745) (by decide)⟩,
⟨p389215476,rename (Reached.reflect (Reached.transpose (rp328967145))) (by decide)⟩,
⟨p389215746,rename (Reached.reflect (Reached.transpose (rp327968145))) (by decide)⟩,
⟨p389216475,rename (Reached.reflect (Reached.transpose (rp328697145))) (by decide)⟩,
⟨p389216745,rename (Reached.reflect (Reached.transpose (rp327698145))) (by decide)⟩,
⟨p421653987,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp321659487)))) (by decide)⟩,
⟨p421695387,rename (Reached.transpose (rp327164985)) (by decide)⟩,
⟨p421753986,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp326159487)))) (by decide)⟩,
⟨p421769385,rename (Reached.transpose (rp327195486)) (by decide)⟩,
⟨p421769835,rename (Reached.transpose (rp328195476)) (by decide)⟩,
⟨p421796835,rename (Reached.transpose (rp328196475)) (by decide)⟩,
⟨p421853976,rename (Reached.transpose (rp326159847)) (by decide)⟩,
⟨p421869735,rename (Reached.transpose (rp328195746)) (by decide)⟩,
⟨p421895376,rename (Reached.transpose (rp327169845)) (by decide)⟩,
⟨p421896735,rename (Reached.transpose (rp328196745)) (by decide)⟩,
⟨p426153987,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp321759486))))) (by decide)⟩,
⟨p426513987,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp321769485)))) (by decide)⟩,
⟨p426519387,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp327195486))))) (by decide)⟩,
⟨p426519837,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp372195486))))) (by decide)⟩,
⟨p427613985,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp327619485)))) (by decide)⟩,
⟨p427619835,rename (rp427619835) (by decide)⟩,
⟨p427698135,rename (Reached.transpose (Reached.reflect (rp382916745))) (by decide)⟩,
⟨p427968135,rename (Reached.transpose (Reached.reflect (rp382915746))) (by decide)⟩,
⟨p428697135,rename (Reached.transpose (Reached.reflect (rp382916475))) (by decide)⟩,
⟨p428967135,rename (Reached.transpose (Reached.reflect (rp382915476))) (by decide)⟩,
⟨p431652987,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp321659847)))) (by decide)⟩,
⟨p431695287,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp328514976))))) (by decide)⟩,
⟨p431752986,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp326159847)))) (by decide)⟩,
⟨p431769285,rename (Reached.transpose (rp372195486)) (by decide)⟩,
⟨p431769825,rename (Reached.transpose (rp382195476)) (by decide)⟩,
⟨p431796825,rename (Reached.transpose (rp382196475)) (by decide)⟩,
⟨p431852976,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp362159847)))) (by decide)⟩,
⟨p431869725,rename (Reached.transpose (rp382195746)) (by decide)⟩,
⟨p431895276,rename (Reached.transpose (rp372169845)) (by decide)⟩,
⟨p431896725,rename (Reached.transpose (rp382196745)) (by decide)⟩,
⟨p436152987,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp321759846)))) (by decide)⟩,
⟨p436195287,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp328519476))))) (by decide)⟩,
⟨p436512987,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp321769845)))) (by decide)⟩,
⟨p436519287,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp328195476))))) (by decide)⟩,
⟨p436519827,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp382195476))))) (by decide)⟩,
⟨p436591287,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp328915476))))) (by decide)⟩,
⟨p436591827,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp382915476))))) (by decide)⟩,
⟨p436598127,rename (Reached.transpose (Reached.reflect (rp328967145))) (by decide)⟩,
⟨p436951287,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp328951476))))) (by decide)⟩,
⟨p437162985,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp327519846)))) (by decide)⟩,
⟨p437512986,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp327169845)))) (by decide)⟩,
⟨p437612985,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp327619845)))) (by decide)⟩,
⟨p437619285,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp427619835)))) (by decide)⟩,
⟨p437691285,rename (rp437691285) (by decide)⟩,
⟨p437698125,rename (Reached.transpose (Reached.reflect (rp328916745))) (by decide)⟩,
⟨p437968125,rename (Reached.transpose (Reached.reflect (rp328915746))) (by decide)⟩,
⟨p438512976,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp372169845)))) (by decide)⟩,
⟨p438697125,rename (Reached.transpose (Reached.reflect (rp328916475))) (by decide)⟩,
⟨p438916725,rename (Reached.reflect (Reached.transpose (rp437691285))) (by decide)⟩,
⟨p438951276,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp438951276))))) (by decide)⟩,
⟨p438957126,rename (Reached.transpose (Reached.reflect (rp328951476))) (by decide)⟩,
⟨p438967125,rename (Reached.transpose (Reached.reflect (rp328915476))) (by decide)⟩,
⟨p462153987,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp321759846))))) (by decide)⟩,
⟨p462195387,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp327519846))))) (by decide)⟩,
⟨p462513987,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp321795846))))) (by decide)⟩,
⟨p463152987,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp321859746))))) (by decide)⟩,
⟨p463512987,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp321869745)))) (by decide)⟩,
⟨p463519287,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp328195746))))) (by decide)⟩,
⟨p463519827,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp382195746))))) (by decide)⟩,
⟨p463591287,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp328915746))))) (by decide)⟩,
⟨p463591827,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp382915746))))) (by decide)⟩,
⟨p463598127,rename (Reached.transpose (Reached.reflect (rp327968145))) (by decide)⟩,
⟨p472163985,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp328519476)))) (by decide)⟩,
⟨p489216735,rename (Reached.reflect (Reached.transpose (rp327691845))) (by decide)⟩,
⟨p489267135,rename (Reached.reflect (Reached.transpose (rp326591847))) (by decide)⟩,
⟨p489351276,rename (Reached.reflect (Reached.transpose (rp328951476))) (by decide)⟩,
⟨p521643987,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp321695487)))) (by decide)⟩,
⟨p521649387,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp327164985))))) (by decide)⟩,
⟨p521649837,rename (Reached.transpose (rp328514976)) (by decide)⟩,
⟨p521749836,rename (Reached.transpose (rp328519476)) (by decide)⟩,
⟨p521769834,rename (Reached.transpose (rp328915476)) (by decide)⟩,
⟨p521794386,rename (Reached.transpose (rp327619485)) (by decide)⟩,
⟨p521796834,rename (Reached.transpose (rp328916475)) (by decide)⟩,
⟨p521849376,rename (Reached.transpose (rp327519846)) (by decide)⟩,
⟨p521869734,rename (Reached.transpose (rp328915746)) (by decide)⟩,
⟨p521894376,rename (Reached.transpose (rp327619845)) (by decide)⟩,
⟨p521896734,rename (Reached.transpose (rp328916745)) (by decide)⟩,
⟨p526143987,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp321769485))))) (by decide)⟩,
⟨p526194387,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp327619485))))) (by decide)⟩,
⟨p526413987,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp321796485))))) (by decide)⟩,
⟨p527143986,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp327195486)))) (by decide)⟩,
⟨p527619834,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp437691285)))) (by decide)⟩,
⟨p527698134,rename (Reached.transpose (Reached.reflect (rp382196745))) (by decide)⟩,
⟨p527968134,rename (Reached.transpose (Reached.reflect (rp382195746))) (by decide)⟩,
⟨p528143976,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp372195486)))) (by decide)⟩,
⟨p528194376,rename (Reached.transpose (rp427619835)) (by decide)⟩,
⟨p528697134,rename (Reached.transpose (Reached.reflect (rp382196475))) (by decide)⟩,
⟨p528914376,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp437691285))))) (by decide)⟩,
⟨p528967134,rename (Reached.transpose (Reached.reflect (rp382195476))) (by decide)⟩,
⟨p531642987,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp321695847)))) (by decide)⟩,
⟨p531762984,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp326591847)))) (by decide)⟩,
⟨p531769824,rename (Reached.transpose (rp382915476)) (by decide)⟩,
⟨p531796824,rename (Reached.transpose (rp382916475)) (by decide)⟩,
⟨p531869724,rename (Reached.transpose (rp382915746)) (by decide)⟩,
⟨p531896724,rename (Reached.transpose (rp382916745)) (by decide)⟩,
⟨p536142987,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp321795846)))) (by decide)⟩,
⟨p536412987,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp321796845)))) (by decide)⟩,
⟨p536419287,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp328196475))))) (by decide)⟩,
⟨p536419827,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp382196475))))) (by decide)⟩,
⟨p536491287,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp328916475))))) (by decide)⟩,
⟨p536491827,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp382916475))))) (by decide)⟩,
⟨p536498127,rename (Reached.transpose (Reached.reflect (rp328697145))) (by decide)⟩,
⟨p537612984,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp327691845)))) (by decide)⟩,
⟨p537698124,rename (Reached.transpose (Reached.reflect (rp328196745))) (by decide)⟩,
⟨p537968124,rename (Reached.transpose (Reached.reflect (rp328195746))) (by decide)⟩,
⟨p538697124,rename (Reached.transpose (Reached.reflect (rp328196475))) (by decide)⟩,
⟨p538916724,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp427619835)))) (by decide)⟩,
⟨p538967124,rename (Reached.transpose (Reached.reflect (rp328195476))) (by decide)⟩,
⟨p541769823,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp328967145)))) (by decide)⟩,
⟨p541796823,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp328697145)))) (by decide)⟩,
⟨p541869723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp327968145)))) (by decide)⟩,
⟨p541896723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp327698145)))) (by decide)⟩,
⟨p547612983,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp327698145)))) (by decide)⟩,
⟨p547619283,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp382916745)))) (by decide)⟩,
⟨p547619823,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp328916745)))) (by decide)⟩,
⟨p547691283,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp382196745)))) (by decide)⟩,
⟨p547691823,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp328196745)))) (by decide)⟩,
⟨p547698123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp321896745)))) (by decide)⟩,
⟨p547968123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp321869745)))) (by decide)⟩,
⟨p548196723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp327691845)))) (by decide)⟩,
⟨p548697123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp321796845)))) (by decide)⟩,
⟨p548916723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp327619845)))) (by decide)⟩,
⟨p548961273,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp372169845)))) (by decide)⟩,
⟨p548961723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp327169845)))) (by decide)⟩,
⟨p548967123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp321769845)))) (by decide)⟩,
⟨p562143987,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp321769845))))) (by decide)⟩,
⟨p562149387,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp327169845))))) (by decide)⟩,
⟨p562149837,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp372169845))))) (by decide)⟩,
⟨p562194387,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp327619845))))) (by decide)⟩,
⟨p562413987,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp321796845))))) (by decide)⟩,
⟨p562914387,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp327691845))))) (by decide)⟩,
⟨p563142987,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp321869745))))) (by decide)⟩,
⟨p563412987,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp321896745))))) (by decide)⟩,
⟨p563419287,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp328196745))))) (by decide)⟩,
⟨p563419827,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp382196745))))) (by decide)⟩,
⟨p563491287,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp328916745))))) (by decide)⟩,
⟨p563491827,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp382916745))))) (by decide)⟩,
⟨p563498127,rename (Reached.transpose (Reached.reflect (rp327698145))) (by decide)⟩,
⟨p569214387,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp327698145))))) (by decide)⟩,
⟨p569241387,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp327968145))))) (by decide)⟩,
⟨p569314287,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp328697145))))) (by decide)⟩,
⟨p569341287,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp328967145))))) (by decide)⟩,
⟨p572143986,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp328195476)))) (by decide)⟩,
⟨p572194386,rename (Reached.transpose (Reached.reflect (Reached.transpose (Reached.reflect (rp427619835))))) (by decide)⟩,
⟨p572413986,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp328196475)))) (by decide)⟩,
⟨p573142986,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp328195746)))) (by decide)⟩,
⟨p573412986,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp328196745)))) (by decide)⟩,
⟨p573498126,rename (Reached.transpose (Reached.reflect (rp327691845))) (by decide)⟩,
⟨p574612983,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp328697145)))) (by decide)⟩,
⟨p574619283,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp382916475)))) (by decide)⟩,
⟨p574619823,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp328916475)))) (by decide)⟩,
⟨p574691283,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp382196475)))) (by decide)⟩,
⟨p574691823,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp328196475)))) (by decide)⟩,
⟨p574698123,rename (Reached.transpose (Reached.reflect (rp321796845))) (by decide)⟩,
⟨p574968123,rename (Reached.transpose (Reached.reflect (rp321795846))) (by decide)⟩,
⟨p579214386,rename (Reached.reflect (Reached.transpose (rp382916745))) (by decide)⟩,
⟨p579241386,rename (Reached.reflect (Reached.transpose (rp382915746))) (by decide)⟩,
⟨p579314286,rename (Reached.reflect (Reached.transpose (rp382916475))) (by decide)⟩,
⟨p579341286,rename (Reached.reflect (Reached.transpose (rp382915476))) (by decide)⟩,
⟨p579348126,rename (Reached.transpose (Reached.reflect (rp326591847))) (by decide)⟩,
⟨p579468123,rename (Reached.transpose (Reached.reflect (rp321695847))) (by decide)⟩,
⟨p582143976,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp382195476)))) (by decide)⟩,
⟨p582196734,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp437691285)))) (by decide)⟩,
⟨p582413976,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp382196475)))) (by decide)⟩,
⟨p582916734,rename (Reached.reflect (Reached.transpose (rp427619835))) (by decide)⟩,
⟨p582967134,rename (Reached.transpose (Reached.reflect (rp372195486))) (by decide)⟩,
⟨p583142976,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp382195746)))) (by decide)⟩,
⟨p583412976,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp382196745)))) (by decide)⟩,
⟨p583491276,rename (Reached.transpose (Reached.reflect (rp437691285))) (by decide)⟩,
⟨p583967124,rename (Reached.transpose (Reached.reflect (rp327195486))) (by decide)⟩,
⟨p584697123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp321796485)))) (by decide)⟩,
⟨p584916723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp327619485)))) (by decide)⟩,
⟨p584967123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp321769485)))) (by decide)⟩,
⟨p589214376,rename (Reached.reflect (Reached.transpose (rp328916745))) (by decide)⟩,
⟨p589216734,rename (Reached.reflect (Reached.transpose (rp327619845))) (by decide)⟩,
⟨p589241376,rename (Reached.reflect (Reached.transpose (rp328915746))) (by decide)⟩,
⟨p589261734,rename (Reached.reflect (Reached.transpose (rp327519846))) (by decide)⟩,
⟨p589314276,rename (Reached.reflect (Reached.transpose (rp328916475))) (by decide)⟩,
⟨p589316724,rename (Reached.reflect (Reached.transpose (rp327619485))) (by decide)⟩,
⟨p589341276,rename (Reached.reflect (Reached.transpose (rp328915476))) (by decide)⟩,
⟨p589361274,rename (Reached.reflect (Reached.transpose (rp328519476))) (by decide)⟩,
⟨p589461273,rename (Reached.reflect (Reached.transpose (rp328514976))) (by decide)⟩,
⟨p589461723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp327164985)))) (by decide)⟩,
⟨p589467123,rename (Reached.transpose (Reached.reflect (rp321695487))) (by decide)⟩,
⟨p621759834,rename (Reached.transpose (rp328951476)) (by decide)⟩,
⟨p621843975,rename (Reached.transpose (rp326591847)) (by decide)⟩,
⟨p621894375,rename (Reached.transpose (rp327691845)) (by decide)⟩,
⟨p638947125,rename (Reached.transpose (Reached.reflect (rp328519476))) (by decide)⟩,
⟨p647512983,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp327968145)))) (by decide)⟩,
⟨p647519283,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp382915746)))) (by decide)⟩,
⟨p647519823,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp328915746)))) (by decide)⟩,
⟨p647591283,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp382195746)))) (by decide)⟩,
⟨p647591823,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp328195746)))) (by decide)⟩,
⟨p647598123,rename (Reached.transpose (Reached.reflect (rp321869745))) (by decide)⟩,
⟨p647958123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp321859746)))) (by decide)⟩,
⟨p648597123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp321795846)))) (by decide)⟩,
⟨p648915723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp327519846)))) (by decide)⟩,
⟨p648957123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp321759846)))) (by decide)⟩,
⟨p672143985,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp328915476)))) (by decide)⟩,
⟨p672153984,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp328951476)))) (by decide)⟩,
⟨p672159834,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp438951276)))) (by decide)⟩,
⟨p672194385,rename (Reached.transpose (rp437691285)) (by decide)⟩,
⟨p672413985,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp328916475)))) (by decide)⟩,
⟨p672598134,rename (Reached.transpose (Reached.reflect (rp372169845))) (by decide)⟩,
⟨p673142985,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp328915746)))) (by decide)⟩,
⟨p673412985,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp328916745)))) (by decide)⟩,
⟨p673419825,rename (Reached.reflect (rp437691285)) (by decide)⟩,
⟨p673491825,rename (Reached.transpose (Reached.reflect (rp427619835))) (by decide)⟩,
⟨p673498125,rename (Reached.transpose (Reached.reflect (rp327619845))) (by decide)⟩,
⟨p673598124,rename (Reached.transpose (Reached.reflect (rp327169845))) (by decide)⟩,
⟨p673948125,rename (Reached.transpose (Reached.reflect (rp327519846))) (by decide)⟩,
⟨p674159823,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp328951476)))) (by decide)⟩,
⟨p674512983,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp328967145)))) (by decide)⟩,
⟨p674519283,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp382915476)))) (by decide)⟩,
⟨p674519823,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp328915476)))) (by decide)⟩,
⟨p674591283,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp382195476)))) (by decide)⟩,
⟨p674591823,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp328195476)))) (by decide)⟩,
⟨p674598123,rename (Reached.transpose (Reached.reflect (rp321769845))) (by decide)⟩,
⟨p674915823,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp328519476)))) (by decide)⟩,
⟨p674958123,rename (Reached.transpose (Reached.reflect (rp321759846))) (by decide)⟩,
⟨p679214385,rename (Reached.reflect (Reached.transpose (rp382196745))) (by decide)⟩,
⟨p679215834,rename (Reached.reflect (Reached.transpose (rp372169845))) (by decide)⟩,
⟨p679241385,rename (Reached.reflect (Reached.transpose (rp382195746))) (by decide)⟩,
⟨p679258134,rename (Reached.reflect (Reached.transpose (rp362159847))) (by decide)⟩,
⟨p679314285,rename (Reached.reflect (Reached.transpose (rp382196475))) (by decide)⟩,
⟨p679341285,rename (Reached.reflect (Reached.transpose (rp382195476))) (by decide)⟩,
⟨p679341825,rename (Reached.reflect (Reached.transpose (rp372195486))) (by decide)⟩,
⟨p679358124,rename (Reached.transpose (Reached.reflect (rp326159847))) (by decide)⟩,
⟨p679415823,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp328514976)))) (by decide)⟩,
⟨p679458123,rename (Reached.transpose (Reached.reflect (rp321659847))) (by decide)⟩,
⟨p682143975,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp382915476)))) (by decide)⟩,
⟨p682413975,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp382916475)))) (by decide)⟩,
⟨p683142975,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp382915746)))) (by decide)⟩,
⟨p683412975,rename (Reached.reflect (Reached.transpose (Reached.reflect (rp382916745)))) (by decide)⟩,
⟨p683491275,rename (Reached.reflect (rp427619835)) (by decide)⟩,
⟨p683497125,rename (Reached.transpose (Reached.reflect (rp327619485))) (by decide)⟩,
⟨p684591273,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp372195486)))) (by decide)⟩,
⟨p684591723,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp327195486)))) (by decide)⟩,
⟨p684597123,rename (Reached.transpose (Reached.reflect (rp321769485))) (by decide)⟩,
⟨p684957123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp321759486)))) (by decide)⟩,
⟨p689214375,rename (Reached.reflect (Reached.transpose (rp328196745))) (by decide)⟩,
⟨p689215734,rename (Reached.reflect (Reached.transpose (rp327169845))) (by decide)⟩,
⟨p689241375,rename (Reached.reflect (Reached.transpose (rp328195746))) (by decide)⟩,
⟨p689257134,rename (Reached.reflect (Reached.transpose (rp326159847))) (by decide)⟩,
⟨p689314275,rename (Reached.reflect (Reached.transpose (rp328196475))) (by decide)⟩,
⟨p689341275,rename (Reached.reflect (Reached.transpose (rp328195476))) (by decide)⟩,
⟨p689341725,rename (Reached.reflect (Reached.transpose (rp327195486))) (by decide)⟩,
⟨p689357124,rename (Reached.reflect (Reached.transpose (rp326159487))) (by decide)⟩,
⟨p689415723,rename (Reached.reflect (Reached.transpose (rp327164985))) (by decide)⟩,
⟨p689457123,rename (Reached.transpose (Reached.reflect (rp321659487))) (by decide)⟩,
⟨p721894365,rename (Reached.transpose (rp327698145)) (by decide)⟩,
⟨p721894635,rename (Reached.transpose (rp328697145)) (by decide)⟩,
⟨p721895364,rename (Reached.transpose (rp327968145)) (by decide)⟩,
⟨p721895634,rename (Reached.transpose (rp328967145)) (by decide)⟩,
⟨p728194365,rename (Reached.reflect (rp382916745)) (by decide)⟩,
⟨p728194635,rename (Reached.reflect (rp382916475)) (by decide)⟩,
⟨p728195364,rename (Reached.reflect (rp382915746)) (by decide)⟩,
⟨p728195634,rename (Reached.reflect (rp382915476)) (by decide)⟩,
⟨p728914365,rename (Reached.reflect (rp382196745)) (by decide)⟩,
⟨p728914635,rename (Reached.reflect (rp382196475)) (by decide)⟩,
⟨p728915364,rename (Reached.reflect (rp382195746)) (by decide)⟩,
⟨p728915634,rename (Reached.reflect (rp382195476)) (by decide)⟩,
⟨p738915624,rename (Reached.reflect (rp372195486)) (by decide)⟩,
⟨p738941265,rename (Reached.reflect (rp372169845)) (by decide)⟩,
⟨p738946125,rename (Reached.transpose (Reached.reflect (rp328514976))) (by decide)⟩,
⟨p748195623,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp326591847)))) (by decide)⟩,
⟨p748596123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp321695847)))) (by decide)⟩,
⟨p748951263,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp362159847)))) (by decide)⟩,
⟨p748951623,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp326159847)))) (by decide)⟩,
⟨p748956123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp321659847)))) (by decide)⟩,
⟨p782143965,rename (Reached.reflect (rp328967145)) (by decide)⟩,
⟨p782159634,rename (Reached.reflect (rp328951476)) (by decide)⟩,
⟨p782194365,rename (Reached.reflect (rp328916745)) (by decide)⟩,
⟨p782194635,rename (Reached.reflect (rp328916475)) (by decide)⟩,
⟨p782195364,rename (Reached.reflect (rp328915746)) (by decide)⟩,
⟨p782195634,rename (Reached.reflect (rp328915476)) (by decide)⟩,
⟨p782413965,rename (Reached.reflect (rp328697145)) (by decide)⟩,
⟨p782591634,rename (Reached.reflect (rp328519476)) (by decide)⟩,
⟨p782596134,rename (Reached.reflect (rp328514976)) (by decide)⟩,
⟨p782914365,rename (Reached.reflect (rp328196745)) (by decide)⟩,
⟨p782914635,rename (Reached.reflect (rp328196475)) (by decide)⟩,
⟨p782915364,rename (Reached.reflect (rp328195746)) (by decide)⟩,
⟨p782915634,rename (Reached.reflect (rp328195476)) (by decide)⟩,
⟨p783142965,rename (Reached.reflect (rp327968145)) (by decide)⟩,
⟨p783412965,rename (Reached.reflect (rp327698145)) (by decide)⟩,
⟨p783419265,rename (Reached.reflect (rp327691845)) (by decide)⟩,
⟨p783491265,rename (Reached.reflect (rp327619845)) (by decide)⟩,
⟨p783491625,rename (Reached.reflect (rp327619485)) (by decide)⟩,
⟨p783591264,rename (Reached.reflect (rp327519846)) (by decide)⟩,
⟨p783596124,rename (Reached.transpose (Reached.reflect (rp327164985))) (by decide)⟩,
⟨p783915624,rename (Reached.reflect (rp327195486)) (by decide)⟩,
⟨p783941265,rename (Reached.reflect (rp327169845)) (by decide)⟩,
⟨p783946125,rename (Reached.reflect (rp327164985)) (by decide)⟩,
⟨p784519263,rename (Reached.reflect (rp326591847)) (by decide)⟩,
⟨p784596123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp321695487)))) (by decide)⟩,
⟨p784951263,rename (Reached.reflect (rp326159847)) (by decide)⟩,
⟨p784951623,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp326159487)))) (by decide)⟩,
⟨p784956123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp321659487)))) (by decide)⟩,
⟨p789214365,rename (Reached.reflect (Reached.transpose (rp321896745))) (by decide)⟩,
⟨p789214635,rename (Reached.reflect (Reached.transpose (rp321796845))) (by decide)⟩,
⟨p789215364,rename (Reached.reflect (Reached.transpose (rp321869745))) (by decide)⟩,
⟨p789215634,rename (Reached.reflect (Reached.transpose (rp321769845))) (by decide)⟩,
⟨p789241365,rename (Reached.reflect (rp321869745)) (by decide)⟩,
⟨p789241635,rename (Reached.reflect (Reached.transpose (rp321795846))) (by decide)⟩,
⟨p789246135,rename (Reached.reflect (Reached.transpose (rp321695847))) (by decide)⟩,
⟨p789251364,rename (Reached.reflect (Reached.transpose (rp321859746))) (by decide)⟩,
⟨p789251634,rename (Reached.reflect (Reached.transpose (rp321759846))) (by decide)⟩,
⟨p789256134,rename (Reached.reflect (Reached.transpose (rp321659847))) (by decide)⟩,
⟨p789314265,rename (Reached.reflect (rp321796845)) (by decide)⟩,
⟨p789314625,rename (Reached.reflect (Reached.transpose (rp321796485))) (by decide)⟩,
⟨p789315264,rename (Reached.reflect (rp321795846)) (by decide)⟩,
⟨p789315624,rename (Reached.reflect (Reached.transpose (rp321769485))) (by decide)⟩,
⟨p789341265,rename (Reached.reflect (rp321769845)) (by decide)⟩,
⟨p789341625,rename (Reached.reflect (rp321769485)) (by decide)⟩,
⟨p789346125,rename (Reached.reflect (Reached.transpose (rp321695487))) (by decide)⟩,
⟨p789351264,rename (Reached.reflect (rp321759846)) (by decide)⟩,
⟨p789351624,rename (Reached.reflect (Reached.transpose (rp321759486))) (by decide)⟩,
⟨p789356124,rename (Reached.reflect (Reached.transpose (rp321659487))) (by decide)⟩,
⟨p789415263,rename (Reached.reflect (rp321695847)) (by decide)⟩,
⟨p789415623,rename (Reached.reflect (rp321695487)) (by decide)⟩,
⟨p789451263,rename (Reached.reflect (rp321659847)) (by decide)⟩,
⟨p789451623,rename (Reached.reflect (rp321659487)) (by decide)⟩,
⟨p789456123,rename (Reached.transpose (Reached.reflect (Reached.transpose (rp321654987)))) (by decide)⟩
]

def low9 : List (List ℕ) := table.map (fun p => word p.1)

theorem length9 (τ : Perm (Fin 9)) (h : word τ ∈ low9) : Reached τ := by
  obtain ⟨p,_,eq⟩ := List.mem_map.mp h
  exact rename p.2 eq
#print axioms length9
end PermanentMod.Frame41.Cert
