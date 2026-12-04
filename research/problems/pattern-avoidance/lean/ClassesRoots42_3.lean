import ClassesBook42
namespace PermanentMod.Cycle42.Library
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem root3 : checkTree book 4 5 [0,1,3,4,2]=true := by decide
theorem root7 : checkTree book 4 5 [0,2,1,4,3]=true := by decide
theorem root11 : checkTree book 4 5 [0,2,4,3,1]=true := by decide
theorem root15 : checkTree book 4 5 [0,3,2,4,1]=true := by decide
theorem root19 : checkTree book 4 5 [0,4,1,3,2]=true := by decide
theorem root23 : checkTree book 4 5 [0,4,3,2,1]=true := by decide
theorem root27 : checkTree book 4 5 [1,0,3,4,2]=true := by decide
theorem root31 : checkTree book 4 5 [1,2,0,4,3]=true := by decide
theorem root35 : checkTree book 4 5 [1,2,4,3,0]=true := by decide
theorem root39 : checkTree book 4 5 [1,3,2,4,0]=true := by decide
theorem root43 : checkTree book 4 5 [1,4,0,3,2]=true := by decide
theorem root47 : checkTree book 4 5 [1,4,3,2,0]=true := by decide
theorem root51 : checkTree book 4 5 [2,0,3,4,1]=true := by decide
theorem root55 : checkTree book 4 5 [2,1,0,4,3]=true := by decide
theorem root59 : checkTree book 4 5 [2,1,4,3,0]=true := by decide
theorem root63 : checkTree book 4 5 [2,3,1,4,0]=true := by decide
theorem root67 : checkTree book 4 5 [2,4,0,3,1]=true := by decide
theorem root71 : checkTree book 4 5 [2,4,3,1,0]=true := by decide
theorem root75 : checkTree book 4 5 [3,0,2,4,1]=true := by decide
theorem root79 : checkTree book 4 5 [3,1,0,4,2]=true := by decide
theorem root83 : checkTree book 4 5 [3,1,4,2,0]=true := by decide
theorem root87 : checkTree book 4 5 [3,2,1,4,0]=true := by decide
theorem root91 : checkTree book 4 5 [3,4,0,2,1]=true := by decide
theorem root95 : checkTree book 4 5 [3,4,2,1,0]=true := by decide
theorem root99 : checkTree book 4 5 [4,0,2,3,1]=true := by decide
theorem root103 : checkTree book 4 5 [4,1,0,3,2]=true := by decide
theorem root107 : checkTree book 4 5 [4,1,3,2,0]=true := by decide
theorem root111 : checkTree book 4 5 [4,2,1,3,0]=true := by decide
theorem root115 : checkTree book 4 5 [4,3,0,2,1]=true := by decide
theorem root119 : checkTree book 4 5 [4,3,2,1,0]=true := by decide
end PermanentMod.Cycle42.Library
