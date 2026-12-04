import ClassesRoots42_0
import ClassesRoots42_1
import ClassesRoots42_2
import ClassesRoots42_3
namespace PermanentMod.Cycle42.Library
set_option maxRecDepth 10000
private def starts : List (List ℕ) := [[0,1,2,3,4],[0,1,2,4,3],[0,1,3,2,4],[0,1,3,4,2],[0,1,4,2,3],[0,1,4,3,2],[0,2,1,3,4],[0,2,1,4,3],[0,2,3,1,4],[0,2,3,4,1],[0,2,4,1,3],[0,2,4,3,1],[0,3,1,2,4],[0,3,1,4,2],[0,3,2,1,4],[0,3,2,4,1],[0,3,4,1,2],[0,3,4,2,1],[0,4,1,2,3],[0,4,1,3,2],[0,4,2,1,3],[0,4,2,3,1],[0,4,3,1,2],[0,4,3,2,1],[1,0,2,3,4],[1,0,2,4,3],[1,0,3,2,4],[1,0,3,4,2],[1,0,4,2,3],[1,0,4,3,2],[1,2,0,3,4],[1,2,0,4,3],[1,2,3,0,4],[1,2,3,4,0],[1,2,4,0,3],[1,2,4,3,0],[1,3,0,2,4],[1,3,0,4,2],[1,3,2,0,4],[1,3,2,4,0],[1,3,4,0,2],[1,3,4,2,0],[1,4,0,2,3],[1,4,0,3,2],[1,4,2,0,3],[1,4,2,3,0],[1,4,3,0,2],[1,4,3,2,0],[2,0,1,3,4],[2,0,1,4,3],[2,0,3,1,4],[2,0,3,4,1],[2,0,4,1,3],[2,0,4,3,1],[2,1,0,3,4],[2,1,0,4,3],[2,1,3,0,4],[2,1,3,4,0],[2,1,4,0,3],[2,1,4,3,0],[2,3,0,1,4],[2,3,0,4,1],[2,3,1,0,4],[2,3,1,4,0],[2,3,4,0,1],[2,3,4,1,0],[2,4,0,1,3],[2,4,0,3,1],[2,4,1,0,3],[2,4,1,3,0],[2,4,3,0,1],[2,4,3,1,0],[3,0,1,2,4],[3,0,1,4,2],[3,0,2,1,4],[3,0,2,4,1],[3,0,4,1,2],[3,0,4,2,1],[3,1,0,2,4],[3,1,0,4,2],[3,1,2,0,4],[3,1,2,4,0],[3,1,4,0,2],[3,1,4,2,0],[3,2,0,1,4],[3,2,0,4,1],[3,2,1,0,4],[3,2,1,4,0],[3,2,4,0,1],[3,2,4,1,0],[3,4,0,1,2],[3,4,0,2,1],[3,4,1,0,2],[3,4,1,2,0],[3,4,2,0,1],[3,4,2,1,0],[4,0,1,2,3],[4,0,1,3,2],[4,0,2,1,3],[4,0,2,3,1],[4,0,3,1,2],[4,0,3,2,1],[4,1,0,2,3],[4,1,0,3,2],[4,1,2,0,3],[4,1,2,3,0],[4,1,3,0,2],[4,1,3,2,0],[4,2,0,1,3],[4,2,0,3,1],[4,2,1,0,3],[4,2,1,3,0],[4,2,3,0,1],[4,2,3,1,0],[4,3,0,1,2],[4,3,0,2,1],[4,3,1,0,2],[4,3,1,2,0],[4,3,2,0,1],[4,3,2,1,0]]
theorem cover : ((List.range 5).reverse.permutations'.all (checkTree book 4 5))=true := by
  apply List.all_eq_true.mpr; intro q h
  have inc : (List.range 5).reverse.permutations' ⊆ starts := by decide
  replace h := inc h
  unfold starts at h
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact root0
  · exact root1
  · exact root2
  · exact root3
  · exact root4
  · exact root5
  · exact root6
  · exact root7
  · exact root8
  · exact root9
  · exact root10
  · exact root11
  · exact root12
  · exact root13
  · exact root14
  · exact root15
  · exact root16
  · exact root17
  · exact root18
  · exact root19
  · exact root20
  · exact root21
  · exact root22
  · exact root23
  · exact root24
  · exact root25
  · exact root26
  · exact root27
  · exact root28
  · exact root29
  · exact root30
  · exact root31
  · exact root32
  · exact root33
  · exact root34
  · exact root35
  · exact root36
  · exact root37
  · exact root38
  · exact root39
  · exact root40
  · exact root41
  · exact root42
  · exact root43
  · exact root44
  · exact root45
  · exact root46
  · exact root47
  · exact root48
  · exact root49
  · exact root50
  · exact root51
  · exact root52
  · exact root53
  · exact root54
  · exact root55
  · exact root56
  · exact root57
  · exact root58
  · exact root59
  · exact root60
  · exact root61
  · exact root62
  · exact root63
  · exact root64
  · exact root65
  · exact root66
  · exact root67
  · exact root68
  · exact root69
  · exact root70
  · exact root71
  · exact root72
  · exact root73
  · exact root74
  · exact root75
  · exact root76
  · exact root77
  · exact root78
  · exact root79
  · exact root80
  · exact root81
  · exact root82
  · exact root83
  · exact root84
  · exact root85
  · exact root86
  · exact root87
  · exact root88
  · exact root89
  · exact root90
  · exact root91
  · exact root92
  · exact root93
  · exact root94
  · exact root95
  · exact root96
  · exact root97
  · exact root98
  · exact root99
  · exact root100
  · exact root101
  · exact root102
  · exact root103
  · exact root104
  · exact root105
  · exact root106
  · exact root107
  · exact root108
  · exact root109
  · exact root110
  · exact root111
  · exact root112
  · exact root113
  · exact root114
  · exact root115
  · exact root116
  · exact root117
  · exact root118
  · exact root119
#print axioms cover
end PermanentMod.Cycle42.Library
