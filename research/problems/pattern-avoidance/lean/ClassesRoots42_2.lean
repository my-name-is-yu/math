import ClassesBook42
namespace PermanentMod.Cycle42.Library
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem root2 : checkTree book 4 5 [0,1,3,2,4]=true := by decide
theorem root6 : checkTree book 4 5 [0,2,1,3,4]=true := by decide
theorem root10 : checkTree book 4 5 [0,2,4,1,3]=true := by decide
theorem root14 : checkTree book 4 5 [0,3,2,1,4]=true := by decide
theorem root18 : checkTree book 4 5 [0,4,1,2,3]=true := by decide
theorem root22 : checkTree book 4 5 [0,4,3,1,2]=true := by decide
theorem root26 : checkTree book 4 5 [1,0,3,2,4]=true := by decide
theorem root30 : checkTree book 4 5 [1,2,0,3,4]=true := by decide
theorem root34 : checkTree book 4 5 [1,2,4,0,3]=true := by decide
theorem root38 : checkTree book 4 5 [1,3,2,0,4]=true := by decide
theorem root42 : checkTree book 4 5 [1,4,0,2,3]=true := by decide
theorem root46 : checkTree book 4 5 [1,4,3,0,2]=true := by decide
theorem root50 : checkTree book 4 5 [2,0,3,1,4]=true := by decide
theorem root54 : checkTree book 4 5 [2,1,0,3,4]=true := by decide
theorem root58 : checkTree book 4 5 [2,1,4,0,3]=true := by decide
theorem root62 : checkTree book 4 5 [2,3,1,0,4]=true := by decide
theorem root66 : checkTree book 4 5 [2,4,0,1,3]=true := by decide
theorem root70 : checkTree book 4 5 [2,4,3,0,1]=true := by decide
theorem root74 : checkTree book 4 5 [3,0,2,1,4]=true := by decide
theorem root78 : checkTree book 4 5 [3,1,0,2,4]=true := by decide
theorem root82 : checkTree book 4 5 [3,1,4,0,2]=true := by decide
theorem root86 : checkTree book 4 5 [3,2,1,0,4]=true := by decide
theorem root90 : checkTree book 4 5 [3,4,0,1,2]=true := by decide
theorem root94 : checkTree book 4 5 [3,4,2,0,1]=true := by decide
theorem root98 : checkTree book 4 5 [4,0,2,1,3]=true := by decide
theorem root102 : checkTree book 4 5 [4,1,0,2,3]=true := by decide
theorem root106 : checkTree book 4 5 [4,1,3,0,2]=true := by decide
theorem root110 : checkTree book 4 5 [4,2,1,0,3]=true := by decide
theorem root114 : checkTree book 4 5 [4,3,0,1,2]=true := by decide
theorem root118 : checkTree book 4 5 [4,3,2,0,1]=true := by decide
end PermanentMod.Cycle42.Library
