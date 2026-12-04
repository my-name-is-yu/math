import ClassesBook42
namespace PermanentMod.Cycle42.Library
set_option maxRecDepth 20000
set_option maxHeartbeats 0
theorem root1 : checkTree book 4 5 [0,1,2,4,3]=true := by decide
theorem root5 : checkTree book 4 5 [0,1,4,3,2]=true := by decide
theorem root9 : checkTree book 4 5 [0,2,3,4,1]=true := by decide
theorem root13 : checkTree book 4 5 [0,3,1,4,2]=true := by decide
theorem root17 : checkTree book 4 5 [0,3,4,2,1]=true := by decide
theorem root21 : checkTree book 4 5 [0,4,2,3,1]=true := by decide
theorem root25 : checkTree book 4 5 [1,0,2,4,3]=true := by decide
theorem root29 : checkTree book 4 5 [1,0,4,3,2]=true := by decide
theorem root33 : checkTree book 4 5 [1,2,3,4,0]=true := by decide
theorem root37 : checkTree book 4 5 [1,3,0,4,2]=true := by decide
theorem root41 : checkTree book 4 5 [1,3,4,2,0]=true := by decide
theorem root45 : checkTree book 4 5 [1,4,2,3,0]=true := by decide
theorem root49 : checkTree book 4 5 [2,0,1,4,3]=true := by decide
theorem root53 : checkTree book 4 5 [2,0,4,3,1]=true := by decide
theorem root57 : checkTree book 4 5 [2,1,3,4,0]=true := by decide
theorem root61 : checkTree book 4 5 [2,3,0,4,1]=true := by decide
theorem root65 : checkTree book 4 5 [2,3,4,1,0]=true := by decide
theorem root69 : checkTree book 4 5 [2,4,1,3,0]=true := by decide
theorem root73 : checkTree book 4 5 [3,0,1,4,2]=true := by decide
theorem root77 : checkTree book 4 5 [3,0,4,2,1]=true := by decide
theorem root81 : checkTree book 4 5 [3,1,2,4,0]=true := by decide
theorem root85 : checkTree book 4 5 [3,2,0,4,1]=true := by decide
theorem root89 : checkTree book 4 5 [3,2,4,1,0]=true := by decide
theorem root93 : checkTree book 4 5 [3,4,1,2,0]=true := by decide
theorem root97 : checkTree book 4 5 [4,0,1,3,2]=true := by decide
theorem root101 : checkTree book 4 5 [4,0,3,2,1]=true := by decide
theorem root105 : checkTree book 4 5 [4,1,2,3,0]=true := by decide
theorem root109 : checkTree book 4 5 [4,2,0,3,1]=true := by decide
theorem root113 : checkTree book 4 5 [4,2,3,1,0]=true := by decide
theorem root117 : checkTree book 4 5 [4,3,1,2,0]=true := by decide
end PermanentMod.Cycle42.Library
