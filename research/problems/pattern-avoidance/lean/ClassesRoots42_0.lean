import ClassesBook42
namespace PermanentMod.Cycle42.Library
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem root0 : checkTree book 4 5 [0,1,2,3,4]=true := by decide
theorem root4 : checkTree book 4 5 [0,1,4,2,3]=true := by decide
theorem root8 : checkTree book 4 5 [0,2,3,1,4]=true := by decide
theorem root12 : checkTree book 4 5 [0,3,1,2,4]=true := by decide
theorem root16 : checkTree book 4 5 [0,3,4,1,2]=true := by decide
theorem root20 : checkTree book 4 5 [0,4,2,1,3]=true := by decide
theorem root24 : checkTree book 4 5 [1,0,2,3,4]=true := by decide
theorem root28 : checkTree book 4 5 [1,0,4,2,3]=true := by decide
theorem root32 : checkTree book 4 5 [1,2,3,0,4]=true := by decide
theorem root36 : checkTree book 4 5 [1,3,0,2,4]=true := by decide
theorem root40 : checkTree book 4 5 [1,3,4,0,2]=true := by decide
theorem root44 : checkTree book 4 5 [1,4,2,0,3]=true := by decide
theorem root48 : checkTree book 4 5 [2,0,1,3,4]=true := by decide
theorem root52 : checkTree book 4 5 [2,0,4,1,3]=true := by decide
theorem root56 : checkTree book 4 5 [2,1,3,0,4]=true := by decide
theorem root60 : checkTree book 4 5 [2,3,0,1,4]=true := by decide
theorem root64 : checkTree book 4 5 [2,3,4,0,1]=true := by decide
theorem root68 : checkTree book 4 5 [2,4,1,0,3]=true := by decide
theorem root72 : checkTree book 4 5 [3,0,1,2,4]=true := by decide
theorem root76 : checkTree book 4 5 [3,0,4,1,2]=true := by decide
theorem root80 : checkTree book 4 5 [3,1,2,0,4]=true := by decide
theorem root84 : checkTree book 4 5 [3,2,0,1,4]=true := by decide
theorem root88 : checkTree book 4 5 [3,2,4,0,1]=true := by decide
theorem root92 : checkTree book 4 5 [3,4,1,0,2]=true := by decide
theorem root96 : checkTree book 4 5 [4,0,1,2,3]=true := by decide
theorem root100 : checkTree book 4 5 [4,0,3,1,2]=true := by decide
theorem root104 : checkTree book 4 5 [4,1,2,0,3]=true := by decide
theorem root108 : checkTree book 4 5 [4,2,0,1,3]=true := by decide
theorem root112 : checkTree book 4 5 [4,2,3,0,1]=true := by decide
theorem root116 : checkTree book 4 5 [4,3,1,0,2]=true := by decide
end PermanentMod.Cycle42.Library
