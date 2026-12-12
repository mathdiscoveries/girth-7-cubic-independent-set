module

import CubicGirth.Sanity
import CubicGirth.TutteCoxeterCount

example : CubicGirth.independentSetCount CubicGirthWitness.graph = 476187 :=
  CubicGirth.independentSetCount_tutteCoxeter

#print axioms CubicGirthWitness.cubic
#print axioms CubicGirthWitness.girthEight
#print axioms CubicGirthSanity.girthEightNonvacuous
#print axioms CubicGirthSanity.girthSevenNonvacuous
#print axioms CubicGirthSanity.edgeCount
#print axioms CubicGirthSanity.edgelessCount
#print axioms CubicGirthSanity.rejectsCountingAdjacentPair
#print axioms CubicGirth.independentSetCount_tutteCoxeter
