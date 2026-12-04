import Core.GridFrameBox
namespace CyclicGrid.Examples.HexTwist
open Equiv Finset AvoidanceClasses GridCycleWalls Pins Pins.FiniteTest
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def mask : Fin 3 → Fin 3 → Option Bool := ![![some true,none,some false],![some false,some false,none],![none,some false,some false]]
def digit : Fin 12 → Fin 12 := ![3,8,11,0,1,4,7,2,5,9,10,6]
private theorem inj : ∀ i j,digit i=digit j → i=j := by decide
noncomputable def mark : PermN 12 := Equiv.ofBijective digit (Finite.injective_iff_bijective.mp fun i j => inj i j)
def bx : Fin 12 → Fin 3 := ![0,0,0,0,1,1,1,1,2,2,2,2]
def by' : Fin 12 → Fin 3 := ![0,0,0,0,1,1,1,1,2,2,2,2]
def gx : Fin 3 → ℕ := ![2,6,10]
def gy : Fin 3 → ℕ := ![2,6,10]
def X : Slots 3 12 := ⟨bx,by intro i j;exact (by decide : ∀ i j,i ≤ j → bx i ≤ bx j) i j,gx,
    by intro i j;exact (by decide : ∀ i j,i ≤ j → gx i ≤ gx j) i j,by decide,by decide⟩
def Y : Slots 3 12 := ⟨by',by intro i j;exact (by decide : ∀ i j,i ≤ j → by' i ≤ by' j) i j,gy,
    by intro i j;exact (by decide : ∀ i j,i ≤ j → gy i ≤ gy j) i j,by decide,by decide⟩
private theorem pass : ∀ r s c d : Fin 13,
    let x := fun i : Fin 12 => label r.val s.val i.val
    let y := fun i : Fin 12 => label c.val d.val i.val
    ok mask digit x y=true → pinnedPoint gx x=true ∧ pinnedPoint gy y=true := by
  intro r s c d x y h
  by_cases h0_6 : r.val≤6
  · by_cases h1_6 : s.val≤6
    · by_cases h2_6 : c.val≤6
      · by_cases h3_6 : d.val≤6
        · exact False.elim (obstruct h 6 11 2 2 (show label r.val s.val 6=2 from lab2 (by omega) (by omega)) (show label r.val s.val 11=2 from lab2 (by omega) (by omega)) (show label c.val d.val 7=2 from lab2 (by omega) (by omega)) (show label c.val d.val 6=2 from lab2 (by omega) (by omega)) (by decide))
        · by_cases h2_3 : c.val≤3
          · by_cases h0_3 : r.val≤3
            · by_cases h1_3 : s.val≤3
              · by_cases h3_9 : d.val≤9
                · by_cases h2_1 : c.val≤1
                  · exact False.elim (obstruct h 5 7 2 1 (show label r.val s.val 5=2 from lab2 (by omega) (by omega)) (show label r.val s.val 7=2 from lab2 (by omega) (by omega)) (show label c.val d.val 4=1 from lab1 (by omega) (by omega)) (show label c.val d.val 2=1 from lab1 (by omega) (by omega)) (by decide))
                  · exact False.elim (obstruct h 3 3 2 0 (show label r.val s.val 3=2 from lab2 (by omega) (by omega)) (show label r.val s.val 3=2 from lab2 (by omega) (by omega)) (show label c.val d.val 0=0 from lab0 (by omega)) (show label c.val d.val 0=0 from lab0 (by omega)) (by decide))
                · exact False.elim (obstruct h 6 8 2 1 (show label r.val s.val 6=2 from lab2 (by omega) (by omega)) (show label r.val s.val 8=2 from lab2 (by omega) (by omega)) (show label c.val d.val 7=1 from lab1 (by omega) (by omega)) (show label c.val d.val 5=1 from lab1 (by omega) (by omega)) (by decide))
              · by_cases h3_9 : d.val≤9
                · by_cases h0_1 : r.val≤1
                  · exact False.elim (obstruct h 2 2 1 2 (show label r.val s.val 2=1 from lab1 (by omega) (by omega)) (show label r.val s.val 2=1 from lab1 (by omega) (by omega)) (show label c.val d.val 11=2 from lab2 (by omega) (by omega)) (show label c.val d.val 11=2 from lab2 (by omega) (by omega)) (by decide))
                  · exact False.elim (obstruct h 0 0 0 1 (show label r.val s.val 0=0 from lab0 (by omega)) (show label r.val s.val 0=0 from lab0 (by omega)) (show label c.val d.val 3=1 from lab1 (by omega) (by omega)) (show label c.val d.val 3=1 from lab1 (by omega) (by omega)) (by decide))
                · exact False.elim (obstruct h 6 8 2 1 (show label r.val s.val 6=2 from lab2 (by omega) (by omega)) (show label r.val s.val 8=2 from lab2 (by omega) (by omega)) (show label c.val d.val 7=1 from lab1 (by omega) (by omega)) (show label c.val d.val 5=1 from lab1 (by omega) (by omega)) (by decide))
            · exact False.elim (obstruct h 0 0 0 1 (show label r.val s.val 0=0 from lab0 (by omega)) (show label r.val s.val 0=0 from lab0 (by omega)) (show label c.val d.val 3=1 from lab1 (by omega) (by omega)) (show label c.val d.val 3=1 from lab1 (by omega) (by omega)) (by decide))
          · exact False.elim (obstruct h 7 7 2 0 (show label r.val s.val 7=2 from lab2 (by omega) (by omega)) (show label r.val s.val 7=2 from lab2 (by omega) (by omega)) (show label c.val d.val 2=0 from lab0 (by omega)) (show label c.val d.val 2=0 from lab0 (by omega)) (by decide))
      · exact False.elim (obstruct h 7 7 2 0 (show label r.val s.val 7=2 from lab2 (by omega) (by omega)) (show label r.val s.val 7=2 from lab2 (by omega) (by omega)) (show label c.val d.val 2=0 from lab0 (by omega)) (show label c.val d.val 2=0 from lab0 (by omega)) (by decide))
    · by_cases h2_6 : c.val≤6
      · by_cases h3_6 : d.val≤6
        · exact False.elim (obstruct h 6 6 1 2 (show label r.val s.val 6=1 from lab1 (by omega) (by omega)) (show label r.val s.val 6=1 from lab1 (by omega) (by omega)) (show label c.val d.val 7=2 from lab2 (by omega) (by omega)) (show label c.val d.val 7=2 from lab2 (by omega) (by omega)) (by decide))
        · by_cases h0_3 : r.val≤3
          · by_cases h2_3 : c.val≤3
            · by_cases h1_9 : s.val≤9
              · by_cases h3_9 : d.val≤9
                · by_cases h0_1 : r.val≤1
                  · exact False.elim (obstruct h 2 2 1 2 (show label r.val s.val 2=1 from lab1 (by omega) (by omega)) (show label r.val s.val 2=1 from lab1 (by omega) (by omega)) (show label c.val d.val 11=2 from lab2 (by omega) (by omega)) (show label c.val d.val 11=2 from lab2 (by omega) (by omega)) (by decide))
                  · exact False.elim (obstruct h 0 0 0 1 (show label r.val s.val 0=0 from lab0 (by omega)) (show label r.val s.val 0=0 from lab0 (by omega)) (show label c.val d.val 3=1 from lab1 (by omega) (by omega)) (show label c.val d.val 3=1 from lab1 (by omega) (by omega)) (by decide))
                · exact False.elim (obstruct h 9 11 2 1 (show label r.val s.val 9=2 from lab2 (by omega) (by omega)) (show label r.val s.val 11=2 from lab2 (by omega) (by omega)) (show label c.val d.val 9=1 from lab1 (by omega) (by omega)) (show label c.val d.val 6=1 from lab1 (by omega) (by omega)) (by decide))
              · by_cases h3_9 : d.val≤9
                · exact False.elim (obstruct h 9 9 1 2 (show label r.val s.val 9=1 from lab1 (by omega) (by omega)) (show label r.val s.val 9=1 from lab1 (by omega) (by omega)) (show label c.val d.val 9=2 from lab2 (by omega) (by omega)) (show label c.val d.val 9=2 from lab2 (by omega) (by omega)) (by decide))
                · exact False.elim (obstruct h 6 8 1 1 (show label r.val s.val 6=1 from lab1 (by omega) (by omega)) (show label r.val s.val 8=1 from lab1 (by omega) (by omega)) (show label c.val d.val 7=1 from lab1 (by omega) (by omega)) (show label c.val d.val 5=1 from lab1 (by omega) (by omega)) (by decide))
            · by_cases h1_9 : s.val≤9
              · by_cases h3_9 : d.val≤9
                · by_cases h0_1 : r.val≤1
                  · exact False.elim (obstruct h 2 2 1 2 (show label r.val s.val 2=1 from lab1 (by omega) (by omega)) (show label r.val s.val 2=1 from lab1 (by omega) (by omega)) (show label c.val d.val 11=2 from lab2 (by omega) (by omega)) (show label c.val d.val 11=2 from lab2 (by omega) (by omega)) (by decide))
                  · by_cases h3_8 : d.val≤8
                    · by_cases h1_8 : s.val≤8
                      · by_cases h2_5 : c.val≤5
                        · by_cases h0_2 : r.val≤2
                          · exact False.elim (obstruct h 2 2 1 2 (show label r.val s.val 2=1 from lab1 (by omega) (by omega)) (show label r.val s.val 2=1 from lab1 (by omega) (by omega)) (show label c.val d.val 11=2 from lab2 (by omega) (by omega)) (show label c.val d.val 11=2 from lab2 (by omega) (by omega)) (by decide))
                          · exact ⟨center (by omega) (by omega) (by omega) (by omega), center (by omega) (by omega) (by omega) (by omega)⟩
                        · exact False.elim (obstruct h 8 8 2 0 (show label r.val s.val 8=2 from lab2 (by omega) (by omega)) (show label r.val s.val 8=2 from lab2 (by omega) (by omega)) (show label c.val d.val 5=0 from lab0 (by omega)) (show label c.val d.val 5=0 from lab0 (by omega)) (by decide))
                      · by_cases h2_5 : c.val≤5
                        · by_cases h0_2 : r.val≤2
                          · exact False.elim (obstruct h 2 2 1 2 (show label r.val s.val 2=1 from lab1 (by omega) (by omega)) (show label r.val s.val 2=1 from lab1 (by omega) (by omega)) (show label c.val d.val 11=2 from lab2 (by omega) (by omega)) (show label c.val d.val 11=2 from lab2 (by omega) (by omega)) (by decide))
                          · exact ⟨center (by omega) (by omega) (by omega) (by omega), center (by omega) (by omega) (by omega) (by omega)⟩
                        · exact False.elim (obstruct h 5 7 1 0 (show label r.val s.val 5=1 from lab1 (by omega) (by omega)) (show label r.val s.val 7=1 from lab1 (by omega) (by omega)) (show label c.val d.val 4=0 from lab0 (by omega)) (show label c.val d.val 2=0 from lab0 (by omega)) (by decide))
                    · exact False.elim (obstruct h 1 1 0 1 (show label r.val s.val 1=0 from lab0 (by omega)) (show label r.val s.val 1=0 from lab0 (by omega)) (show label c.val d.val 8=1 from lab1 (by omega) (by omega)) (show label c.val d.val 8=1 from lab1 (by omega) (by omega)) (by decide))
                · exact False.elim (obstruct h 9 11 2 1 (show label r.val s.val 9=2 from lab2 (by omega) (by omega)) (show label r.val s.val 11=2 from lab2 (by omega) (by omega)) (show label c.val d.val 9=1 from lab1 (by omega) (by omega)) (show label c.val d.val 6=1 from lab1 (by omega) (by omega)) (by decide))
              · by_cases h3_9 : d.val≤9
                · exact False.elim (obstruct h 9 9 1 2 (show label r.val s.val 9=1 from lab1 (by omega) (by omega)) (show label r.val s.val 9=1 from lab1 (by omega) (by omega)) (show label c.val d.val 9=2 from lab2 (by omega) (by omega)) (show label c.val d.val 9=2 from lab2 (by omega) (by omega)) (by decide))
                · by_cases h0_1 : r.val≤1
                  · exact False.elim (obstruct h 1 6 1 1 (show label r.val s.val 1=1 from lab1 (by omega) (by omega)) (show label r.val s.val 6=1 from lab1 (by omega) (by omega)) (show label c.val d.val 8=1 from lab1 (by omega) (by omega)) (show label c.val d.val 7=1 from lab1 (by omega) (by omega)) (by decide))
                  · exact False.elim (obstruct h 1 1 0 1 (show label r.val s.val 1=0 from lab0 (by omega)) (show label r.val s.val 1=0 from lab0 (by omega)) (show label c.val d.val 8=1 from lab1 (by omega) (by omega)) (show label c.val d.val 8=1 from lab1 (by omega) (by omega)) (by decide))
          · by_cases h2_3 : c.val≤3
            · exact False.elim (obstruct h 0 0 0 1 (show label r.val s.val 0=0 from lab0 (by omega)) (show label r.val s.val 0=0 from lab0 (by omega)) (show label c.val d.val 3=1 from lab1 (by omega) (by omega)) (show label c.val d.val 3=1 from lab1 (by omega) (by omega)) (by decide))
            · by_cases h3_9 : d.val≤9
              · by_cases h1_9 : s.val≤9
                · by_cases h0_5 : r.val≤5
                  · by_cases h2_5 : c.val≤5
                    · exact ⟨center (by omega) (by omega) (by omega) (by omega), center (by omega) (by omega) (by omega) (by omega)⟩
                    · by_cases h1_8 : s.val≤8
                      · exact False.elim (obstruct h 8 8 2 0 (show label r.val s.val 8=2 from lab2 (by omega) (by omega)) (show label r.val s.val 8=2 from lab2 (by omega) (by omega)) (show label c.val d.val 5=0 from lab0 (by omega)) (show label c.val d.val 5=0 from lab0 (by omega)) (by decide))
                      · exact False.elim (obstruct h 5 7 1 0 (show label r.val s.val 5=1 from lab1 (by omega) (by omega)) (show label r.val s.val 7=1 from lab1 (by omega) (by omega)) (show label c.val d.val 4=0 from lab0 (by omega)) (show label c.val d.val 2=0 from lab0 (by omega)) (by decide))
                  · exact False.elim (obstruct h 3 4 0 0 (show label r.val s.val 3=0 from lab0 (by omega)) (show label r.val s.val 4=0 from lab0 (by omega)) (show label c.val d.val 0=0 from lab0 (by omega)) (show label c.val d.val 1=0 from lab0 (by omega)) (by decide))
                · exact False.elim (obstruct h 9 9 1 2 (show label r.val s.val 9=1 from lab1 (by omega) (by omega)) (show label r.val s.val 9=1 from lab1 (by omega) (by omega)) (show label c.val d.val 9=2 from lab2 (by omega) (by omega)) (show label c.val d.val 9=2 from lab2 (by omega) (by omega)) (by decide))
              · exact False.elim (obstruct h 1 1 0 1 (show label r.val s.val 1=0 from lab0 (by omega)) (show label r.val s.val 1=0 from lab0 (by omega)) (show label c.val d.val 8=1 from lab1 (by omega) (by omega)) (show label c.val d.val 8=1 from lab1 (by omega) (by omega)) (by decide))
      · by_cases h3_6 : d.val≤6
        · by_cases h0_3 : r.val≤3
          · by_cases h3_3 : d.val≤3
            · by_cases h1_9 : s.val≤9
              · exact False.elim (obstruct h 11 11 2 0 (show label r.val s.val 11=2 from lab2 (by omega) (by omega)) (show label r.val s.val 11=2 from lab2 (by omega) (by omega)) (show label c.val d.val 6=0 from lab0 (by omega)) (show label c.val d.val 6=0 from lab0 (by omega)) (by decide))
              · exact False.elim (obstruct h 5 7 1 0 (show label r.val s.val 5=1 from lab1 (by omega) (by omega)) (show label r.val s.val 7=1 from lab1 (by omega) (by omega)) (show label c.val d.val 4=0 from lab0 (by omega)) (show label c.val d.val 2=0 from lab0 (by omega)) (by decide))
            · by_cases h1_9 : s.val≤9
              · exact False.elim (obstruct h 11 11 2 0 (show label r.val s.val 11=2 from lab2 (by omega) (by omega)) (show label r.val s.val 11=2 from lab2 (by omega) (by omega)) (show label c.val d.val 6=0 from lab0 (by omega)) (show label c.val d.val 6=0 from lab0 (by omega)) (by decide))
              · exact False.elim (obstruct h 5 7 1 0 (show label r.val s.val 5=1 from lab1 (by omega) (by omega)) (show label r.val s.val 7=1 from lab1 (by omega) (by omega)) (show label c.val d.val 4=0 from lab0 (by omega)) (show label c.val d.val 2=0 from lab0 (by omega)) (by decide))
          · by_cases h3_3 : d.val≤3
            · by_cases h1_9 : s.val≤9
              · exact False.elim (obstruct h 11 11 2 0 (show label r.val s.val 11=2 from lab2 (by omega) (by omega)) (show label r.val s.val 11=2 from lab2 (by omega) (by omega)) (show label c.val d.val 6=0 from lab0 (by omega)) (show label c.val d.val 6=0 from lab0 (by omega)) (by decide))
              · by_cases h2_9 : c.val≤9
                · exact False.elim (obstruct h 9 9 1 2 (show label r.val s.val 9=1 from lab1 (by omega) (by omega)) (show label r.val s.val 9=1 from lab1 (by omega) (by omega)) (show label c.val d.val 9=2 from lab2 (by omega) (by omega)) (show label c.val d.val 9=2 from lab2 (by omega) (by omega)) (by decide))
                · exact False.elim (obstruct h 0 1 0 0 (show label r.val s.val 0=0 from lab0 (by omega)) (show label r.val s.val 1=0 from lab0 (by omega)) (show label c.val d.val 3=0 from lab0 (by omega)) (show label c.val d.val 8=0 from lab0 (by omega)) (by decide))
            · by_cases h1_9 : s.val≤9
              · exact False.elim (obstruct h 11 11 2 0 (show label r.val s.val 11=2 from lab2 (by omega) (by omega)) (show label r.val s.val 11=2 from lab2 (by omega) (by omega)) (show label c.val d.val 6=0 from lab0 (by omega)) (show label c.val d.val 6=0 from lab0 (by omega)) (by decide))
              · by_cases h2_9 : c.val≤9
                · exact False.elim (obstruct h 9 9 1 2 (show label r.val s.val 9=1 from lab1 (by omega) (by omega)) (show label r.val s.val 9=1 from lab1 (by omega) (by omega)) (show label c.val d.val 9=2 from lab2 (by omega) (by omega)) (show label c.val d.val 9=2 from lab2 (by omega) (by omega)) (by decide))
                · exact False.elim (obstruct h 0 1 0 0 (show label r.val s.val 0=0 from lab0 (by omega)) (show label r.val s.val 1=0 from lab0 (by omega)) (show label c.val d.val 3=0 from lab0 (by omega)) (show label c.val d.val 8=0 from lab0 (by omega)) (by decide))
        · by_cases h0_3 : r.val≤3
          · by_cases h1_9 : s.val≤9
            · exact False.elim (obstruct h 11 11 2 0 (show label r.val s.val 11=2 from lab2 (by omega) (by omega)) (show label r.val s.val 11=2 from lab2 (by omega) (by omega)) (show label c.val d.val 6=0 from lab0 (by omega)) (show label c.val d.val 6=0 from lab0 (by omega)) (by decide))
            · exact False.elim (obstruct h 5 7 1 0 (show label r.val s.val 5=1 from lab1 (by omega) (by omega)) (show label r.val s.val 7=1 from lab1 (by omega) (by omega)) (show label c.val d.val 4=0 from lab0 (by omega)) (show label c.val d.val 2=0 from lab0 (by omega)) (by decide))
          · by_cases h1_9 : s.val≤9
            · exact False.elim (obstruct h 11 11 2 0 (show label r.val s.val 11=2 from lab2 (by omega) (by omega)) (show label r.val s.val 11=2 from lab2 (by omega) (by omega)) (show label c.val d.val 6=0 from lab0 (by omega)) (show label c.val d.val 6=0 from lab0 (by omega)) (by decide))
            · by_cases h2_9 : c.val≤9
              · by_cases h3_9 : d.val≤9
                · exact False.elim (obstruct h 9 9 1 2 (show label r.val s.val 9=1 from lab1 (by omega) (by omega)) (show label r.val s.val 9=1 from lab1 (by omega) (by omega)) (show label c.val d.val 9=2 from lab2 (by omega) (by omega)) (show label c.val d.val 9=2 from lab2 (by omega) (by omega)) (by decide))
                · by_cases h0_5 : r.val≤5
                  · exact False.elim (obstruct h 5 7 1 0 (show label r.val s.val 5=1 from lab1 (by omega) (by omega)) (show label r.val s.val 7=1 from lab1 (by omega) (by omega)) (show label c.val d.val 4=0 from lab0 (by omega)) (show label c.val d.val 2=0 from lab0 (by omega)) (by decide))
                  · exact False.elim (obstruct h 0 5 0 0 (show label r.val s.val 0=0 from lab0 (by omega)) (show label r.val s.val 5=0 from lab0 (by omega)) (show label c.val d.val 3=0 from lab0 (by omega)) (show label c.val d.val 4=0 from lab0 (by omega)) (by decide))
              · exact False.elim (obstruct h 0 1 0 0 (show label r.val s.val 0=0 from lab0 (by omega)) (show label r.val s.val 1=0 from lab0 (by omega)) (show label c.val d.val 3=0 from lab0 (by omega)) (show label c.val d.val 8=0 from lab0 (by omega)) (by decide))
  · by_cases h2_6 : c.val≤6
    · by_cases h3_6 : d.val≤6
      · exact False.elim (obstruct h 1 6 0 2 (show label r.val s.val 1=0 from lab0 (by omega)) (show label r.val s.val 6=0 from lab0 (by omega)) (show label c.val d.val 8=2 from lab2 (by omega) (by omega)) (show label c.val d.val 7=2 from lab2 (by omega) (by omega)) (by decide))
      · by_cases h1_6 : s.val≤6
        · by_cases h2_3 : c.val≤3
          · exact False.elim (obstruct h 0 0 0 1 (show label r.val s.val 0=0 from lab0 (by omega)) (show label r.val s.val 0=0 from lab0 (by omega)) (show label c.val d.val 3=1 from lab1 (by omega) (by omega)) (show label c.val d.val 3=1 from lab1 (by omega) (by omega)) (by decide))
          · exact False.elim (obstruct h 3 4 0 0 (show label r.val s.val 3=0 from lab0 (by omega)) (show label r.val s.val 4=0 from lab0 (by omega)) (show label c.val d.val 0=0 from lab0 (by omega)) (show label c.val d.val 1=0 from lab0 (by omega)) (by decide))
        · by_cases h2_3 : c.val≤3
          · exact False.elim (obstruct h 0 0 0 1 (show label r.val s.val 0=0 from lab0 (by omega)) (show label r.val s.val 0=0 from lab0 (by omega)) (show label c.val d.val 3=1 from lab1 (by omega) (by omega)) (show label c.val d.val 3=1 from lab1 (by omega) (by omega)) (by decide))
          · exact False.elim (obstruct h 3 4 0 0 (show label r.val s.val 3=0 from lab0 (by omega)) (show label r.val s.val 4=0 from lab0 (by omega)) (show label c.val d.val 0=0 from lab0 (by omega)) (show label c.val d.val 1=0 from lab0 (by omega)) (by decide))
    · exact False.elim (obstruct h 0 5 0 0 (show label r.val s.val 0=0 from lab0 (by omega)) (show label r.val s.val 5=0 from lab0 (by omega)) (show label c.val d.val 3=0 from lab0 (by omega)) (show label c.val d.val 4=0 from lab0 (by omega)) (by decide))
noncomputable def frame : Frame mask 12 where
  X := X
  Y := Y
  mark := mark
  valid := ⟨X.mono,Y.mono,by
    change ∀ i j,bx i=bx j → by' (digit i)=by' (digit j) →
      ∃ s,mask (bx i) (by' (digit i))=some s ∧ (i<j → if s then digit j<digit i else digit i<digit j)
    decide⟩
  align := by decide
  lock := by
    intro u v h
    have ex := funext (encode3 u h.1)
    have ey := funext (encode3 v h.2.1)
    have z := ok_of_fits mask mark u v h
    change ok mask digit u v=true at z
    have e := pass (cut u 1) (cut u 2) (cut v 1) (cut v 2) (by simpa only [←ex,←ey] using z)
    change Locks X u ∧ Locks Y v
    exact ⟨locked X _ (by simpa only [X,←ex] using e.1),locked Y _ (by simpa only [Y,←ey] using e.2)⟩
end CyclicGrid.Examples.HexTwist
