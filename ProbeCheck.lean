import Problems.Hodge.Millennium
open MillenniumHodge VarietyDefinition
universe u1 u2 u3

-- 检查：IsCanonical 的三个 anchor 合起来能不能钉住 cycle_class？
#check @MillenniumHodge.HodgeTheoryRealization.IsCanonical
#check @MillenniumHodge.ClayHodge

-- 检查 hodge_class 定义是否依赖 hodge_subspace
#check @VarietyDefinition.HodgeData.hodge_class
