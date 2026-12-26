# Lean source index

All modules reachable by importing [Conclusion](LargeGaps/Conclusion.lean), in dependency order. The final column lists direct project imports.

| Module | Lines | Imports |
|---|---:|---|
| [Line](LargeGaps/Line.lean) | 65 | — |
| [FourError](LargeGaps/FourError.lean) | 34 | — |
| [Subpower](LargeGaps/Subpower.lean) | 76 | — |
| [Cap](LargeGaps/Cap.lean) | 32 | Subpower |
| [LcmWeight](LargeGaps/LcmWeight.lean) | 51 | Cap |
| [Poisson](LargeGaps/Poisson.lean) | 52 | — |
| [Affine](LargeGaps/Affine.lean) | 37 | — |
| [Period](LargeGaps/Period.lean) | 57 | Poisson, Affine |
| [Multiplier](LargeGaps/Multiplier.lean) | 26 | Period |
| [Decay](LargeGaps/Decay.lean) | 54 | Period |
| [Difference](LargeGaps/Difference.lean) | 61 | Multiplier, Decay |
| [Scale](LargeGaps/Scale.lean) | 22 | Subpower |
| [Collision](LargeGaps/Collision.lean) | 114 | — |
| [Divisors](LargeGaps/Divisors.lean) | 81 | — |
| [ReciprocalCount](LargeGaps/ReciprocalCount.lean) | 52 | Divisors, Subpower |
| [Energy](LargeGaps/Energy.lean) | 38 | ReciprocalCount |
| [Lift](LargeGaps/Lift.lean) | 64 | Collision, Energy |
| [Base](LargeGaps/Base.lean) | 89 | — |
| [Average](LargeGaps/Average.lean) | 45 | Base |
| [Triple](LargeGaps/Triple.lean) | 46 | Lift, Average |
| [Trilinear](LargeGaps/Trilinear.lean) | 65 | Triple, Cap |
| [Separation](LargeGaps/Separation.lean) | 26 | Triple |
| [Variation](LargeGaps/Variation.lean) | 33 | Separation |
| [Controlled](LargeGaps/Controlled.lean) | 40 | Variation |
| [Smooth](LargeGaps/Smooth.lean) | 32 | Trilinear, Controlled |
| [Box](LargeGaps/Box.lean) | 36 | Difference, Scale, Smooth |
| [BoxSum](LargeGaps/BoxSum.lean) | 41 | Box |
| [ResidueSum](LargeGaps/ResidueSum.lean) | 40 | BoxSum |
| [Frequency](LargeGaps/Frequency.lean) | 38 | Decay |
| [Truncate](LargeGaps/Truncate.lean) | 28 | Frequency |
| [ShortPeriod](LargeGaps/ShortPeriod.lean) | 34 | Truncate |
| [FactorPhase](LargeGaps/FactorPhase.lean) | 36 | ResidueSum, ShortPeriod |
| [Compress](LargeGaps/Compress.lean) | 37 | Subpower |
| [BoxEstimate](LargeGaps/BoxEstimate.lean) | 47 | BoxSum, Compress |
| [DyadicSplit](LargeGaps/DyadicSplit.lean) | 29 | BoxEstimate |
| [SplitFour](LargeGaps/SplitFour.lean) | 39 | DyadicSplit |
| [HarmonicSum](LargeGaps/HarmonicSum.lean) | 31 | — |
| [BlockBudget](LargeGaps/BlockBudget.lean) | 22 | Compress |
| [Bundle](LargeGaps/Bundle.lean) | 45 | BoxEstimate, HarmonicSum, BlockBudget |
| [Segment](LargeGaps/Segment.lean) | 60 | SplitFour, Bundle |
| [Direct](LargeGaps/Direct.lean) | 33 | Segment, ResidueSum |
| [Mode](LargeGaps/Mode.lean) | 43 | FactorPhase, Direct |
| [ModeRegion](LargeGaps/ModeRegion.lean) | 45 | Mode |
| [Inversion](LargeGaps/Inversion.lean) | 44 | — |
| [Common](LargeGaps/Common.lean) | 51 | Inversion |
| [Reindex](LargeGaps/Reindex.lean) | 40 | Common |
| [ModeSum](LargeGaps/ModeSum.lean) | 48 | ModeRegion, Reindex |
| [Paired](LargeGaps/Paired.lean) | 39 | LcmWeight, ModeSum |
| [Expansion](LargeGaps/Expansion.lean) | 44 | FourError, Paired |
| [FourSum](LargeGaps/FourSum.lean) | 67 | Expansion |
| [Progression](LargeGaps/Progression.lean) | 60 | — |
| [Primitive](LargeGaps/Primitive.lean) | 43 | Progression, Base |
| [Determinants](LargeGaps/Determinants.lean) | 75 | Primitive |
| [Avoidance](LargeGaps/Avoidance.lean) | 62 | Determinants |
| [Reduced](LargeGaps/Reduced.lean) | 76 | Avoidance |
| [Template](LargeGaps/Template.lean) | 64 | Reduced |
| [Placement](LargeGaps/Placement.lean) | 62 | Template |
| [Moments](LargeGaps/Moments.lean) | 45 | Base |
| [Groups](LargeGaps/Groups.lean) | 46 | Moments |
| [Forms](LargeGaps/Forms.lean) | 106 | Placement, Groups |
| [Parameters](LargeGaps/Parameters.lean) | 70 | Base |
| [Layout](LargeGaps/Layout.lean) | 64 | Forms, Parameters |
| [Admissible](LargeGaps/Admissible.lean) | 62 | Forms |
| [Obstruction](LargeGaps/Obstruction.lean) | 50 | Base |
| [Reduction](LargeGaps/Reduction.lean) | 98 | Obstruction |
| [Multiplicity](LargeGaps/Multiplicity.lean) | 38 | Reduction |
| [Occupation](LargeGaps/Occupation.lean) | 51 | Groups |
| [Extraction](LargeGaps/Extraction.lean) | 66 | Multiplicity, Occupation |
| [Output](LargeGaps/Output.lean) | 56 | Layout, Admissible, Extraction |
| [Index](LargeGaps/Index.lean) | 46 | Output |
| [Interval](LargeGaps/Interval.lean) | 59 | Output |
| [Geometry](LargeGaps/Geometry.lean) | 51 | Index, Interval |
| [Local](LargeGaps/Local.lean) | 58 | — |
| [LocalDiff](LargeGaps/LocalDiff.lean) | 23 | Local |
| [LocalProduct](LargeGaps/LocalProduct.lean) | 39 | LocalDiff |
| [Correction](LargeGaps/Correction.lean) | 31 | LocalProduct |
| [LocalLimit](LargeGaps/LocalLimit.lean) | 41 | Correction |
| [Infinite](LargeGaps/Infinite.lean) | 33 | — |
| [EulerTail](LargeGaps/EulerTail.lean) | 48 | LocalLimit, Infinite |
| [Density](LargeGaps/Density.lean) | 48 | EulerTail |
| [Positive](LargeGaps/Positive.lean) | 37 | Density |
| [Waves](LargeGaps/Waves.lean) | 38 | Positive |
| [Pole](LargeGaps/Pole.lean) | 36 | — |
| [ExtractZeta](LargeGaps/ExtractZeta.lean) | 44 | Waves, Pole |
| [Prune](LargeGaps/Prune.lean) | 39 | ExtractZeta |
| [FullEuler](LargeGaps/FullEuler.lean) | 52 | Prune |
| [Presieve](LargeGaps/Presieve.lean) | 43 | FullEuler |
| [Normalize](LargeGaps/Normalize.lean) | 62 | Presieve |
| [ZetaBound](LargeGaps/ZetaBound.lean) | 32 | — |
| [PoleControl](LargeGaps/PoleControl.lean) | 40 | Pole, ZetaBound |
| [Majorant](LargeGaps/Majorant.lean) | 49 | PoleControl |
| [Uniform](LargeGaps/Uniform.lean) | 41 | Normalize, Majorant |
| [RawBound](LargeGaps/RawBound.lean) | 52 | Uniform |
| [Choices](LargeGaps/Choices.lean) | 48 | RawBound |
| [Allocation](LargeGaps/Allocation.lean) | 49 | Choices |
| [Packet](LargeGaps/Packet.lean) | 41 | Allocation |
| [Active](LargeGaps/Active.lean) | 49 | Allocation |
| [FiniteEuler](LargeGaps/FiniteEuler.lean) | 47 | Packet, Active |
| [Spectrum](LargeGaps/Spectrum.lean) | 55 | FiniteEuler |
| [Integrated](LargeGaps/Integrated.lean) | 62 | Spectrum |
| [SignalBound](LargeGaps/SignalBound.lean) | 51 | Integrated |
| [FiniteMean](LargeGaps/FiniteMean.lean) | 44 | SignalBound |
| [Pad](LargeGaps/Pad.lean) | 53 | FiniteMean |
| [Stabilize](LargeGaps/Stabilize.lean) | 46 | Pad |
| [MeanLimit](LargeGaps/MeanLimit.lean) | 31 | Stabilize |
| [Laplace](LargeGaps/Laplace.lean) | 40 | MeanLimit |
| [LaplaceBound](LargeGaps/LaplaceBound.lean) | 39 | Laplace |
| [EnergyIntegral](LargeGaps/EnergyIntegral.lean) | 42 | LaplaceBound |
| [Transform](LargeGaps/Transform.lean) | 36 | Integrated |
| [SquareFormula](LargeGaps/SquareFormula.lean) | 55 | EnergyIntegral, Transform |
| [Tensor](LargeGaps/Tensor.lean) | 47 | Line, SquareFormula |
| [RealLine](LargeGaps/RealLine.lean) | 43 | Tensor |
| [IntegrateLine](LargeGaps/IntegrateLine.lean) | 42 | Tensor |
| [Combination](LargeGaps/Combination.lean) | 52 | RealLine, IntegrateLine |
| [SupportBound](LargeGaps/SupportBound.lean) | 30 | MeanLimit |
| [CoefficientLimit](LargeGaps/CoefficientLimit.lean) | 43 | SquareFormula, SupportBound |
| [RealMean](LargeGaps/RealMean.lean) | 70 | Combination, CoefficientLimit |
| [LogScale](LargeGaps/LogScale.lean) | 43 | RealMean |
| [SquareTuples](LargeGaps/SquareTuples.lean) | 56 | LogScale |
| [Recover](LargeGaps/Recover.lean) | 67 | SquareTuples |
| [TupleSquare](LargeGaps/TupleSquare.lean) | 51 | Recover |
| [Screen](LargeGaps/Screen.lean) | 73 | Geometry, TupleSquare |
| [PrimeRoots](LargeGaps/PrimeRoots.lean) | 44 | Screen |
| [CombineCRT](LargeGaps/CombineCRT.lean) | 34 | PrimeRoots |
| [HitClass](LargeGaps/HitClass.lean) | 37 | CombineCRT |
| [Rounding](LargeGaps/Rounding.lean) | 52 | HitClass |
| [Sample](LargeGaps/Sample.lean) | 56 | Rounding |
| [LineSize](LargeGaps/LineSize.lean) | 31 | Sample |
| [FiberSize](LargeGaps/FiberSize.lean) | 59 | Sample |
| [PairSupport](LargeGaps/PairSupport.lean) | 60 | FiberSize |
| [OmegaMoment](LargeGaps/OmegaMoment.lean) | 75 | — |
| [WeightedBV](LargeGaps/WeightedBV.lean) | 56 | OmegaMoment, Average |
| [Collect](LargeGaps/Collect.lean) | 59 | PairSupport, WeightedBV |
| [SmallError](LargeGaps/SmallError.lean) | 50 | LogScale |
| [Ordinary](LargeGaps/Ordinary.lean) | 51 | LineSize, Collect, SmallError |
| [Shelf](LargeGaps/Shelf.lean) | 53 | RealLine |
| [ShelfEnergy](LargeGaps/ShelfEnergy.lean) | 53 | Shelf |
| [Orthogonal](LargeGaps/Orthogonal.lean) | 64 | LogScale, ShelfEnergy |
| [BoxMass](LargeGaps/BoxMass.lean) | 59 | Orthogonal |
| [BoxCut](LargeGaps/BoxCut.lean) | 42 | BoxMass |
| [BoxEnergy](LargeGaps/BoxEnergy.lean) | 46 | BoxCut |
| [BoxSection](LargeGaps/BoxSection.lean) | 48 | BoxEnergy |
| [SectionMass](LargeGaps/SectionMass.lean) | 51 | BoxSection |
| [RestrictBox](LargeGaps/RestrictBox.lean) | 57 | SectionMass |
| [SectionSupport](LargeGaps/SectionSupport.lean) | 40 | RestrictBox |
| [WeightEnergy](LargeGaps/WeightEnergy.lean) | 54 | SectionSupport |
| [BinScale](LargeGaps/BinScale.lean) | 86 | WeightEnergy |
| [Shape](LargeGaps/Shape.lean) | 69 | BinScale |
| [Growth](LargeGaps/Growth.lean) | 57 | Shape |
| [Ramp](LargeGaps/Ramp.lean) | 66 | ShelfEnergy |
| [AuxWeight](LargeGaps/AuxWeight.lean) | 95 | Ramp |
| [Extra](LargeGaps/Extra.lean) | 69 | AuxWeight, LogScale |
| [Atoms](LargeGaps/Atoms.lean) | 78 | Subpower |
| [Design](LargeGaps/Design.lean) | 94 | Ordinary, Growth, Extra, Atoms |
| [Rough](LargeGaps/Rough.lean) | 68 | Subpower |
| [RoughDivisor](LargeGaps/RoughDivisor.lean) | 36 | Rough |
| [SieveSplit](LargeGaps/SieveSplit.lean) | 70 | Design, RoughDivisor |
| [Pin](LargeGaps/Pin.lean) | 43 | SieveSplit |
| [SectionSum](LargeGaps/SectionSum.lean) | 60 | Pin |
| [SubLines](LargeGaps/SubLines.lean) | 47 | SectionSum |
| [Trim](LargeGaps/Trim.lean) | 47 | SubLines |
| [FullCycle](LargeGaps/FullCycle.lean) | 41 | Trim |
| [TrimSquare](LargeGaps/TrimSquare.lean) | 43 | Trim |
| [CycleMean](LargeGaps/CycleMean.lean) | 33 | FullCycle, TrimSquare |
| [Slope](LargeGaps/Slope.lean) | 30 | SubLines |
| [Route](LargeGaps/Route.lean) | 63 | CycleMean, Slope |
| [LastRoot](LargeGaps/LastRoot.lean) | 50 | Route |
| [Signs](LargeGaps/Signs.lean) | 47 | ShortPeriod |
| [UnitClass](LargeGaps/UnitClass.lean) | 20 | Affine |
| [CountAP](LargeGaps/CountAP.lean) | 44 | Signs, UnitClass |
| [CountMode](LargeGaps/CountMode.lean) | 31 | CountAP, Mode |
| [LcmInput](LargeGaps/LcmInput.lean) | 46 | ModeSum |
| [PairInput](LargeGaps/PairInput.lean) | 36 | Paired, LcmInput |
| [Config](LargeGaps/Config.lean) | 53 | CountMode, Expansion, PairInput |
| [PassageClass](LargeGaps/PassageClass.lean) | 49 | LastRoot, Config |
| [FlagCounts](LargeGaps/FlagCounts.lean) | 42 | PassageClass |
| [FlagAP](LargeGaps/FlagAP.lean) | 33 | FlagCounts |
| [FlagFour](LargeGaps/FlagFour.lean) | 61 | FourSum, FlagAP |
| [Score](LargeGaps/Score.lean) | 59 | Design, RoughDivisor |
| [InnerWeight](LargeGaps/InnerWeight.lean) | 31 | FourSum, Score |
| [Response](LargeGaps/Response.lean) | 68 | FlagFour, InnerWeight |
| [OddLine](LargeGaps/OddLine.lean) | 74 | Response |
| [OddMass](LargeGaps/OddMass.lean) | 44 | OddLine |
| [Gram](LargeGaps/Gram.lean) | 49 | Collision |
| [Bessel](LargeGaps/Bessel.lean) | 55 | Gram |
| [CharBlocks](LargeGaps/CharBlocks.lean) | 44 | Bessel |
| [PrimitiveChar](LargeGaps/PrimitiveChar.lean) | 62 | CharBlocks |
| [CharSieve](LargeGaps/CharSieve.lean) | 60 | PrimitiveChar |
| [CharMultiples](LargeGaps/CharMultiples.lean) | 43 | CharSieve |
| [OddCross](LargeGaps/OddCross.lean) | 42 | OddMass, CharMultiples |
| [PrimeGram](LargeGaps/PrimeGram.lean) | 66 | OddCross |
| [PrimeBessel](LargeGaps/PrimeBessel.lean) | 36 | PrimeGram |
| [FixedAP](LargeGaps/FixedAP.lean) | 78 | — |
| [Powers](LargeGaps/Powers.lean) | 35 | FixedAP |
| [PowerTail](LargeGaps/PowerTail.lean) | 47 | PrimeBessel, Powers |
| [MangoldtBessel](LargeGaps/MangoldtBessel.lean) | 52 | PowerTail |
| [LogWave](LargeGaps/LogWave.lean) | 44 | Line, MangoldtBessel |
| [BilinearWave](LargeGaps/BilinearWave.lean) | 47 | LogWave |
| [BlockMean](LargeGaps/BlockMean.lean) | 31 | BilinearWave |
| [PrefixEnergy](LargeGaps/PrefixEnergy.lean) | 45 | BlockMean |
| [DyadicEnergy](LargeGaps/DyadicEnergy.lean) | 50 | PrefixEnergy |
| [AllEnergy](LargeGaps/AllEnergy.lean) | 44 | DyadicEnergy |
| [Symmetry](LargeGaps/Symmetry.lean) | 46 | — |
| [VaughanWeight](LargeGaps/VaughanWeight.lean) | 70 | Symmetry, WeightedBV, Rough |
| [BlockControl](LargeGaps/BlockControl.lean) | 60 | AllEnergy, VaughanWeight |
| [Controls](LargeGaps/Controls.lean) | 62 | BlockControl |
| [Probe](LargeGaps/Probe.lean) | 61 | Controls |
| [ProbeSplit](LargeGaps/ProbeSplit.lean) | 44 | Probe, DyadicSplit |
| [ProbeMean](LargeGaps/ProbeMean.lean) | 46 | ProbeSplit |
| [ShortProduct](LargeGaps/ShortProduct.lean) | 57 | ProbeMean |
| [LambdaPair](LargeGaps/LambdaPair.lean) | 37 | ShortProduct |
| [PartialCharacter](LargeGaps/PartialCharacter.lean) | 34 | CharBlocks |
| [CharVariation](LargeGaps/CharVariation.lean) | 57 | PartialCharacter, Probe, Decay |
| [TypeOne](LargeGaps/TypeOne.lean) | 67 | LambdaPair, CharVariation |
| [TypeWeights](LargeGaps/TypeWeights.lean) | 43 | TypeOne |
| [SelbergWeights](LargeGaps/SelbergWeights.lean) | 63 | TypeWeights |
| [SelbergMean](LargeGaps/SelbergMean.lean) | 48 | SelbergWeights |
| [VaughanMean](LargeGaps/VaughanMean.lean) | 43 | TypeWeights |
| [LogSize](LargeGaps/LogSize.lean) | 55 | SelbergMean, VaughanMean |
| [Cost](LargeGaps/Cost.lean) | 50 | LogSize |
| [LargeCost](LargeGaps/LargeCost.lean) | 28 | Cost |
| [Switch](LargeGaps/Switch.lean) | 48 | LogSize |
| [SwitchCost](LargeGaps/SwitchCost.lean) | 43 | Switch, Cost |
| [SmallCost](LargeGaps/SmallCost.lean) | 33 | SwitchCost |
| [LogTest](LargeGaps/LogTest.lean) | 35 | LargeCost, SmallCost |
| [WindowRange](LargeGaps/WindowRange.lean) | 42 | LogTest |
| [UniformMean](LargeGaps/UniformMean.lean) | 49 | WindowRange |
| [OmegaPower](LargeGaps/OmegaPower.lean) | 45 | UniformMean |
| [PrimeProbe](LargeGaps/PrimeProbe.lean) | 58 | UniformMean |
| [PrimeUniform](LargeGaps/PrimeUniform.lean) | 45 | PrimeProbe |
| [Shell](LargeGaps/Shell.lean) | 55 | OmegaPower, PrimeUniform |
| [ShellTail](LargeGaps/ShellTail.lean) | 41 | Shell |
| [CharHead](LargeGaps/CharHead.lean) | 41 | ShellTail |
| [PrimitiveList](LargeGaps/PrimitiveList.lean) | 54 | CharHead |
| [OrthogonalAP](LargeGaps/OrthogonalAP.lean) | 31 | PrimitiveList |
| [ProbeAP](LargeGaps/ProbeAP.lean) | 45 | OrthogonalAP |
| [ProbeLine](LargeGaps/ProbeLine.lean) | 52 | ProbeAP |
| [Force](LargeGaps/Force.lean) | 48 | Stabilize, Trim |
| [ForcedEuler](LargeGaps/ForcedEuler.lean) | 59 | Force |
| [ForcedMean](LargeGaps/ForcedMean.lean) | 62 | ForcedEuler |
| [AbsEuler](LargeGaps/AbsEuler.lean) | 49 | ForcedMean |
| [ForcedLimit](LargeGaps/ForcedLimit.lean) | 33 | AbsEuler |
| [ExactLog](LargeGaps/ExactLog.lean) | 35 | Ordinary |
| [ForcedLog](LargeGaps/ForcedLog.lean) | 50 | ForcedLimit, ExactLog |
| [PhaseGroup](LargeGaps/PhaseGroup.lean) | 53 | ForcedLog |
| [ConductorPart](LargeGaps/ConductorPart.lean) | 60 | PhaseGroup |
| [PartCost](LargeGaps/PartCost.lean) | 41 | ConductorPart, Shell |
| [ResiduePhase](LargeGaps/ResiduePhase.lean) | 48 | PartCost |
| [PhaseEstimate](LargeGaps/PhaseEstimate.lean) | 47 | ResiduePhase |
| [ProbeSize](LargeGaps/ProbeSize.lean) | 29 | PhaseEstimate, ProbeAP |
| [ProbeSquare](LargeGaps/ProbeSquare.lean) | 36 | ProbeLine, ProbeSize, CycleMean |
| [ProbeTerm](LargeGaps/ProbeTerm.lean) | 38 | ProbeSquare, Slope |
| [ProbeIdentity](LargeGaps/ProbeIdentity.lean) | 35 | ProbeTerm |
| [CharTheta](LargeGaps/CharTheta.lean) | 44 | PrimeProbe |
| [LogIncrement](LargeGaps/LogIncrement.lean) | 59 | PrimeProbe |
| [ThetaAbel](LargeGaps/ThetaAbel.lean) | 33 | CharTheta, LogIncrement |
| [CharMean](LargeGaps/CharMean.lean) | 39 | CharHead |
| [FixedProbe](LargeGaps/FixedProbe.lean) | 64 | ThetaAbel, CharMean |
| [ProbeBudget](LargeGaps/ProbeBudget.lean) | 49 | ProbeIdentity, FixedProbe |
| [ProbeError](LargeGaps/ProbeError.lean) | 27 | ProbeBudget |
| [LogBand](LargeGaps/LogBand.lean) | 54 | ProbeError, Ramp |
| [BandRange](LargeGaps/BandRange.lean) | 32 | LogBand |
| [Delog](LargeGaps/Delog.lean) | 43 | SmallError |
| [BandTheta](LargeGaps/BandTheta.lean) | 33 | LogBand, Delog |
| [BandMass](LargeGaps/BandMass.lean) | 54 | BandRange, BandTheta |
| [TestSquare](LargeGaps/TestSquare.lean) | 41 | SubLines |
| [Reorder](LargeGaps/Reorder.lean) | 44 | SectionSum |
| [ScoreOn](LargeGaps/ScoreOn.lean) | 51 | Score, Reorder |
| [ScoreLimit](LargeGaps/ScoreLimit.lean) | 56 | ScoreOn |
| [LocalMeans](LargeGaps/LocalMeans.lean) | 62 | ScoreLimit |
| [PrimeSlice](LargeGaps/PrimeSlice.lean) | 57 | LocalMeans |
| [PrimeMain](LargeGaps/PrimeMain.lean) | 51 | PrimeSlice, Delog |
| [PrimeTest](LargeGaps/PrimeTest.lean) | 52 | TestSquare, PrimeMain |
| [BandSquare](LargeGaps/BandSquare.lean) | 46 | BandMass, PrimeTest |
| [BandSharp](LargeGaps/BandSharp.lean) | 84 | BandSquare |
| [BandError](LargeGaps/BandError.lean) | 62 | BandSharp |
| [BandCompare](LargeGaps/BandCompare.lean) | 29 | BandError |
| [BandOrder](LargeGaps/BandOrder.lean) | 38 | BandCompare |
| [BandLimit](LargeGaps/BandLimit.lean) | 55 | BandOrder |
| [PrimeUnconditional](LargeGaps/PrimeUnconditional.lean) | 26 | BandLimit |
| [CommonCycle](LargeGaps/CommonCycle.lean) | 46 | Response |
| [RouteScale](LargeGaps/RouteScale.lean) | 52 | Response |
| [RouteConfig](LargeGaps/RouteConfig.lean) | 33 | CommonCycle, RouteScale |
| [PathMass](LargeGaps/PathMass.lean) | 31 | Response |
| [ConfigError](LargeGaps/ConfigError.lean) | 32 | Config |
| [Saving](LargeGaps/Saving.lean) | 36 | Subpower |
| [BundleTotal](LargeGaps/BundleTotal.lean) | 60 | Bundle, Saving |
| [CountLevels](LargeGaps/CountLevels.lean) | 35 | SplitFour, BundleTotal |
| [RegionTotal](LargeGaps/RegionTotal.lean) | 46 | Segment, CountLevels |
| [LcmTotal](LargeGaps/LcmTotal.lean) | 36 | LcmInput, RegionTotal |
| [PairTotal](LargeGaps/PairTotal.lean) | 43 | PairInput, LcmTotal |
| [TotalError](LargeGaps/TotalError.lean) | 34 | ConfigError, PairTotal |
| [WeightedNorm](LargeGaps/WeightedNorm.lean) | 24 | TotalError |
| [SmoothError](LargeGaps/SmoothError.lean) | 38 | RouteConfig, PathMass, WeightedNorm |
| [SmoothLimit](LargeGaps/SmoothLimit.lean) | 43 | SmoothError, LocalMeans |
| [WindowCover](LargeGaps/WindowCover.lean) | 52 | Response |
| [SharpBound](LargeGaps/SharpBound.lean) | 46 | WindowCover, SmoothError |
| [Allowance](LargeGaps/Allowance.lean) | 37 | SmoothLimit, SharpBound |
| [RootCount](LargeGaps/RootCount.lean) | 34 | TestSquare |
| [Centered](LargeGaps/Centered.lean) | 45 | RootCount |
| [Mask](LargeGaps/Mask.lean) | 58 | Centered |
| [MaskedBound](LargeGaps/MaskedBound.lean) | 29 | Mask |
| [PrimeDifference](LargeGaps/PrimeDifference.lean) | 45 | SieveSplit |
| [AwayLine](LargeGaps/AwayLine.lean) | 53 | MaskedBound, PrimeDifference |
| [MarkLine](LargeGaps/MarkLine.lean) | 48 | AwayLine, Reorder |
| [ShiftTest](LargeGaps/ShiftTest.lean) | 58 | MarkLine |
| [ThirdMoment](LargeGaps/ThirdMoment.lean) | 36 | ShiftTest |
| [WaveEnvelope](LargeGaps/WaveEnvelope.lean) | 61 | ThirdMoment |
| [UniformIntegral](LargeGaps/UniformIntegral.lean) | 61 | Integrated |
| [SpectralError](LargeGaps/SpectralError.lean) | 42 | UniformIntegral, CoefficientLimit |
| [SquareError](LargeGaps/SquareError.lean) | 34 | SpectralError |
| [WaveSquare](LargeGaps/WaveSquare.lean) | 20 | WaveEnvelope, SquareError |
| [DiffSigned](LargeGaps/DiffSigned.lean) | 25 | WaveSquare, ExactLog |
| [FreeLine](LargeGaps/FreeLine.lean) | 37 | MaskedBound |
| [MarkedCompare](LargeGaps/MarkedCompare.lean) | 37 | FreeLine, MarkLine |
| [LossUnion](LargeGaps/LossUnion.lean) | 49 | MarkedCompare, ScoreLimit |
| [PoolError](LargeGaps/PoolError.lean) | 42 | SmallError, Rounding |
| [CenterLimit](LargeGaps/CenterLimit.lean) | 48 | LossUnion, PoolError |
| [PrimeHarmonic](LargeGaps/PrimeHarmonic.lean) | 53 | Rounding |
| [PrimeBudget](LargeGaps/PrimeBudget.lean) | 35 | PrimeHarmonic |
| [LossPassage](LargeGaps/LossPassage.lean) | 41 | LocalMeans, CenterLimit, PrimeBudget |
| [DiffMain](LargeGaps/DiffMain.lean) | 43 | DiffSigned, LossPassage |
| [DiffEnergy](LargeGaps/DiffEnergy.lean) | 53 | MarkLine |
| [DiffRound](LargeGaps/DiffRound.lean) | 44 | DiffEnergy, LossPassage |
| [DiffRatio](LargeGaps/DiffRatio.lean) | 44 | DiffMain, DiffRound |
| [AffineWindow](LargeGaps/AffineWindow.lean) | 42 | PrimeTest |
| [PrimeError](LargeGaps/PrimeError.lean) | 34 | PrimeTest |
| [LogSaving](LargeGaps/LogSaving.lean) | 51 | PrimeError |
| [TransferAP](LargeGaps/TransferAP.lean) | 31 | AffineWindow, Slope, LogSaving |
| [TrivialAP](LargeGaps/TrivialAP.lean) | 62 | TransferAP |
| [ThetaCap](LargeGaps/ThetaCap.lean) | 46 | TrivialAP |
| [PrimePassage](LargeGaps/PrimePassage.lean) | 62 | ThetaCap |
| [Diagonal](LargeGaps/Diagonal.lean) | 25 | LocalMeans |
| [Variance](LargeGaps/Variance.lean) | 65 | Moments |
| [Coordinates](LargeGaps/Coordinates.lean) | 94 | Extraction, Variance |
| [Budget](LargeGaps/Budget.lean) | 52 | Coordinates |
| [Passage](LargeGaps/Passage.lean) | 88 | Geometry, Budget |
| [Extrema](LargeGaps/Extrema.lean) | 29 | Passage |
| [Rescale](LargeGaps/Rescale.lean) | 24 | Extrema |
| [Establish](LargeGaps/Establish.lean) | 81 | Diagonal, Rescale |
| [FromLocal](LargeGaps/FromLocal.lean) | 34 | Establish |
| [TwoInputs](LargeGaps/TwoInputs.lean) | 40 | DiffRatio, PrimePassage, FromLocal |
| [Joint](LargeGaps/Joint.lean) | 28 | Allowance, TwoInputs |
| [Conclusion](LargeGaps/Conclusion.lean) | 37 | PrimeUnconditional, Joint |
