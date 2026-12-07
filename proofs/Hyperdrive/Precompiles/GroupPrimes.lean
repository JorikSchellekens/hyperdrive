import Hyperdrive.Precompiles.PrimeCerts

/-!
# Primality certificates for the curve group orders

The prime factors of the group orders used in EcCount.lean's counting
arguments, same scheme as `PrimeCerts.lean` (trial division below
4 * 10^6, Pocklington above, each certificate's factors proved first):

- `bls12_r_prime`: r, the order of the bls12-381 groups G1 and G2;
- `bls12_h2_prime`: the 450-bit prime factor of the bls12-381 G2
  cofactor h2 = 13^2 23^2 2713 11953 262069 L;
- `bn254_h2_prime`: the 178-bit prime factor of the bn254 G2 cofactor
  2p - r = 10069 5864401 1875725156269 L2.
-/

namespace Hyperdrive.PrecompileProof.Prime

theorem pr_125527 : IsPrime 125527 := prime_of_trial 125527 355 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_906349 : IsPrime 906349 := prime_of_trial 906349 953 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_52435875175126190479447740508185965837690552500527637822603658699938581184513 : IsPrime 52435875175126190479447740508185965837690552500527637822603658699938581184513 :=
  pocklington 52435875175126190479447740508185965837690552500527637822603658699938581184513 7 255 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 11, 19, 10177, 125527, 859267, 906349, 906349]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_11 (all_cons pr_19 (all_cons pr_10177 (all_cons pr_125527 (all_cons pr_859267 (all_cons pr_906349 (all_cons pr_906349 all_nil))))))))))))))))))))))))))))))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_631 : IsPrime 631 := prime_of_trial 631 26 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_4920833 : IsPrime 4920833 :=
  pocklington 4920833 3 23 [2, 2, 2, 2, 2, 2, 2, 2, 2, 7]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_7 all_nil))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_83 : IsPrime 83 := prime_of_trial 83 10 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_52872661 : IsPrime 52872661 :=
  pocklington 52872661 2 26 [2, 2, 3, 3, 5, 83]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_5 (all_cons pr_83 all_nil))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_373 : IsPrime 373 := prime_of_trial 373 20 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_8329 : IsPrime 8329 := prime_of_trial 8329 92 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_37501 : IsPrime 37501 := prime_of_trial 37501 194 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_661873 : IsPrime 661873 := prime_of_trial 661873 814 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_103 : IsPrime 103 := prime_of_trial 103 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_19759 : IsPrime 19759 := prime_of_trial 19759 141 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_12211063 : IsPrime 12211063 :=
  pocklington 12211063 5 24 [2, 3, 103, 19759]
    (all_cons pr_2 (all_cons pr_3 (all_cons pr_103 (all_cons pr_19759 all_nil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_1307 : IsPrime 1307 := prime_of_trial 1307 37 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_1402724681 : IsPrime 1402724681 :=
  pocklington 1402724681 3 31 [2, 2, 2, 5, 7, 1307]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_5 (all_cons pr_7 (all_cons pr_1307 all_nil))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_68059 : IsPrime 68059 := prime_of_trial 68059 261 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_16297965815447 : IsPrime 16297965815447 :=
  pocklington 16297965815447 5 44 [2, 7, 7, 7, 68059]
    (all_cons pr_2 (all_cons pr_7 (all_cons pr_7 (all_cons pr_7 (all_cons pr_68059 all_nil)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_37 : IsPrime 37 := prime_of_trial 37 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_225493 : IsPrime 225493 := prime_of_trial 225493 475 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_151 : IsPrime 151 := prime_of_trial 151 13 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_810774871 : IsPrime 810774871 :=
  pocklington 810774871 11 30 [2, 3, 5, 89, 151]
    (all_cons pr_2 (all_cons pr_3 (all_cons pr_5 (all_cons pr_89 (all_cons pr_151 all_nil)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_63240439939 : IsPrime 63240439939 :=
  pocklington 63240439939 3 36 [2, 3, 13, 810774871]
    (all_cons pr_2 (all_cons pr_3 (all_cons pr_13 (all_cons pr_810774871 all_nil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_1770732318293 : IsPrime 1770732318293 :=
  pocklington 1770732318293 2 41 [2, 2, 7, 63240439939]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_7 (all_cons pr_63240439939 all_nil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_21561538103037546247 : IsPrime 21561538103037546247 :=
  pocklington 21561538103037546247 5 65 [2, 3, 3, 3, 225493, 1770732318293]
    (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_3 (all_cons pr_225493 (all_cons pr_1770732318293 all_nil))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_86246152412150184989 : IsPrime 86246152412150184989 :=
  pocklington 86246152412150184989 2 67 [2, 2, 21561538103037546247]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_21561538103037546247 all_nil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_2731 : IsPrime 2731 := prime_of_trial 2731 53 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_57697 : IsPrime 57697 := prime_of_trial 57697 241 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_2969 : IsPrime 2969 := prime_of_trial 2969 55 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_197539 : IsPrime 197539 := prime_of_trial 197539 445 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_6716327 : IsPrime 6716327 :=
  pocklington 6716327 5 23 [2, 17, 197539]
    (all_cons pr_2 (all_cons pr_17 (all_cons pr_197539 all_nil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_40297963 : IsPrime 40297963 :=
  pocklington 40297963 2 26 [2, 3, 6716327]
    (all_cons pr_2 (all_cons pr_3 (all_cons pr_6716327 all_nil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_241787779 : IsPrime 241787779 :=
  pocklington 241787779 2 28 [2, 3, 40297963]
    (all_cons pr_2 (all_cons pr_3 (all_cons pr_40297963 all_nil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_1435735831703 : IsPrime 1435735831703 :=
  pocklington 1435735831703 5 41 [2, 2969, 241787779]
    (all_cons pr_2 (all_cons pr_2969 (all_cons pr_241787779 all_nil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_149 : IsPrime 149 := prime_of_trial 149 13 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_907 : IsPrime 907 := prime_of_trial 907 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_541 : IsPrime 541 := prime_of_trial 541 24 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_12192593745179 : IsPrime 12192593745179 :=
  pocklington 12192593745179 2 44 [2, 7, 11, 107, 541]
    (all_cons pr_2 (all_cons pr_7 (all_cons pr_11 (all_cons pr_107 (all_cons pr_541 all_nil)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_512088937297519 : IsPrime 512088937297519 :=
  pocklington 512088937297519 6 49 [2, 3, 7, 12192593745179]
    (all_cons pr_2 (all_cons pr_3 (all_cons pr_7 (all_cons pr_12192593745179 all_nil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_1857858664515398933 : IsPrime 1857858664515398933 :=
  pocklington 1857858664515398933 2 61 [2, 2, 907, 512088937297519]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_907 (all_cons pr_512088937297519 all_nil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_22294303974184787197 : IsPrime 22294303974184787197 :=
  pocklington 22294303974184787197 14 65 [2, 2, 3, 1857858664515398933]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_1857858664515398933 all_nil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_19931107752921199754119 : IsPrime 19931107752921199754119 :=
  pocklington 19931107752921199754119 3 75 [2, 3, 149, 22294303974184787197]
    (all_cons pr_2 (all_cons pr_3 (all_cons pr_149 (all_cons pr_22294303974184787197 all_nil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_81162125843606155545104998607900118769099783 : IsPrime 81162125843606155545104998607900118769099783 :=
  pocklington 81162125843606155545104998607900118769099783 5 146 [2, 3, 3, 2731, 57697, 1435735831703, 19931107752921199754119]
    (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_2731 (all_cons pr_57697 (all_cons pr_1435735831703 (all_cons pr_19931107752921199754119 all_nil)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_26935696298915610574513298451669528361624243820491956655650666425177 : IsPrime 26935696298915610574513298451669528361624243820491956655650666425177 :=
  pocklington 26935696298915610574513298451669528361624243820491956655650666425177 3 224 [2, 2, 2, 13, 37, 86246152412150184989, 81162125843606155545104998607900118769099783]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_13 (all_cons pr_37 (all_cons pr_86246152412150184989 (all_cons pr_81162125843606155545104998607900118769099783 all_nil)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_4638704574076146691498289350639807119782054683906549022985642612861209609656189848749536921852444848596916990932297 : IsPrime 4638704574076146691498289350639807119782054683906549022985642612861209609656189848749536921852444848596916990932297 :=
  pocklington 4638704574076146691498289350639807119782054683906549022985642612861209609656189848749536921852444848596916990932297 3 381 [2, 2, 2, 373, 8329, 37501, 661873, 12211063, 1402724681, 16297965815447, 26935696298915610574513298451669528361624243820491956655650666425177]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_373 (all_cons pr_8329 (all_cons pr_37501 (all_cons pr_661873 (all_cons pr_12211063 (all_cons pr_1402724681 (all_cons pr_16297965815447 (all_cons pr_26935696298915610574513298451669528361624243820491956655650666425177 all_nil)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_402096035359507321594726366720466575392706800671181159425656785868777272553337714697862511267018014931937703598282857976535744623203249 : IsPrime 402096035359507321594726366720466575392706800671181159425656785868777272553337714697862511267018014931937703598282857976535744623203249 :=
  pocklington 402096035359507321594726366720466575392706800671181159425656785868777272553337714697862511267018014931937703598282857976535744623203249 13 448 [2, 2, 2, 2, 3, 11, 631, 4920833, 52872661, 4638704574076146691498289350639807119782054683906549022985642612861209609656189848749536921852444848596916990932297]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_11 (all_cons pr_631 (all_cons pr_4920833 (all_cons pr_52872661 (all_cons pr_4638704574076146691498289350639807119782054683906549022985642612861209609656189848749536921852444848596916990932297 all_nil))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_2713 : IsPrime 2713 := prime_of_trial 2713 53 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_11953 : IsPrime 11953 := prime_of_trial 11953 110 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_262069 : IsPrime 262069 := prime_of_trial 262069 512 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_10069 : IsPrime 10069 := prime_of_trial 10069 101 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_5864401 : IsPrime 5864401 :=
  pocklington 5864401 38 23 [2, 2, 2, 2, 3, 3, 3, 3, 5]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_3 (all_cons pr_3 (all_cons pr_5 all_nil)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_601379 : IsPrime 601379 := prime_of_trial 601379 776 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_17367825521 : IsPrime 17367825521 :=
  pocklington 17367825521 3 35 [2, 2, 2, 2, 5, 19, 19, 601379]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_5 (all_cons pr_19 (all_cons pr_19 (all_cons pr_601379 all_nil))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_1875725156269 : IsPrime 1875725156269 :=
  pocklington 1875725156269 2 41 [2, 2, 3, 3, 3, 17367825521]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_3 (all_cons pr_17367825521 all_nil))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_59 : IsPrime 59 := prime_of_trial 59 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_43 : IsPrime 43 := prime_of_trial 43 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_133769 : IsPrime 133769 := prime_of_trial 133769 366 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_1309000310535827101 : IsPrime 1309000310535827101 :=
  pocklington 1309000310535827101 2 61 [2, 2, 3, 5, 5, 43, 133769]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_5 (all_cons pr_5 (all_cons pr_43 (all_cons pr_133769 all_nil)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_1233079 : IsPrime 1233079 := prime_of_trial 1233079 1111 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_1031 : IsPrime 1031 := prime_of_trial 1031 33 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_77339 : IsPrime 77339 := prime_of_trial 77339 279 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_677736056450657 : IsPrime 677736056450657 :=
  pocklington 677736056450657 3 50 [2, 2, 2, 2, 2, 7, 23, 83, 983]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_7 (all_cons pr_23 (all_cons pr_83 (all_cons pr_983 all_nil)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_209661715479349446893 : IsPrime 209661715479349446893 :=
  pocklington 209661715479349446893 2 68 [2, 2, 77339, 677736056450657]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_77339 (all_cons pr_677736056450657 all_nil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_3458579658547348475946929 : IsPrime 3458579658547348475946929 :=
  pocklington 3458579658547348475946929 3 82 [2, 2, 2, 2, 1031, 209661715479349446893]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_1031 (all_cons pr_209661715479349446893 all_nil))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_213235097339095295568608163219551 : IsPrime 213235097339095295568608163219551 :=
  pocklington 213235097339095295568608163219551 31 108 [2, 5, 5, 1233079, 3458579658547348475946929]
    (all_cons pr_2 (all_cons pr_5 (all_cons pr_5 (all_cons pr_1233079 (all_cons pr_3458579658547348475946929 all_nil)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_197620364512881247228717050342013327560683201906968909 : IsPrime 197620364512881247228717050342013327560683201906968909 :=
  pocklington 197620364512881247228717050342013327560683201906968909 2 178 [2, 2, 3, 59, 1309000310535827101, 213235097339095295568608163219551]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_59 (all_cons pr_1309000310535827101 (all_cons pr_213235097339095295568608163219551 all_nil))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bls12_r_prime : IsPrime 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001 :=
  pr_52435875175126190479447740508185965837690552500527637822603658699938581184513

theorem bls12_h2_prime :
    IsPrime 402096035359507321594726366720466575392706800671181159425656785868777272553337714697862511267018014931937703598282857976535744623203249 :=
  pr_402096035359507321594726366720466575392706800671181159425656785868777272553337714697862511267018014931937703598282857976535744623203249

theorem bn254_h2_prime : IsPrime 197620364512881247228717050342013327560683201906968909 :=
  pr_197620364512881247228717050342013327560683201906968909

end Hyperdrive.PrecompileProof.Prime
