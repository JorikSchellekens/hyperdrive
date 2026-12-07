import Hyperdrive.Precompiles.Prime

/-!
# Primality certificates for the bls12-381, secp256k1 and secp256r1 base fields

Same scheme as the bn254 certificates in `Prime.lean`: each prime below
4 * 10^6 by `prime_of_trial`, each larger one by `pocklington` with the
smallest factors of n - 1 whose product F has (F + 1)^2 > n, and the
smallest witness a. Primes already proved in `Prime.lean` are reused.

Main results: `bls12_p_prime`, `secp256k1_p_prime`, `secp256r1_p_prime`.
-/

namespace Hyperdrive.PrecompileProof.Prime

theorem pr_10177 : IsPrime 10177 := prime_of_trial 10177 101 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_859267 : IsPrime 859267 := prime_of_trial 859267 927 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_113 : IsPrime 113 := prime_of_trial 113 11 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_755057 : IsPrime 755057 := prime_of_trial 755057 869 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_19 : IsPrime 19 := prime_of_trial 19 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_3819663927398918131021 : IsPrime 3819663927398918131021 :=
  pocklington 3819663927398918131021 6 72 [2, 2, 3, 3, 5, 19, 113, 755057]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_5 (all_cons pr_19 (all_cons pr_113 (all_cons pr_755057 all_nil))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_3373 : IsPrime 3373 := prime_of_trial 3373 59 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_1125266252156850182658904441386709967 : IsPrime 1125266252156850182658904441386709967 :=
  pocklington 1125266252156850182658904441386709967 5 120 [2, 3373, 3819663927398918131021]
    (all_cons pr_2 (all_cons pr_3373 (all_cons pr_3819663927398918131021 all_nil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_53 : IsPrime 53 := prime_of_trial 53 8 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_409 : IsPrime 409 := prime_of_trial 409 21 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_43591 : IsPrime 43591 := prime_of_trial 43591 209 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_927093389 : IsPrime 927093389 :=
  pocklington 927093389 3 30 [2, 2, 13, 409, 43591]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_13 (all_cons pr_409 (all_cons pr_43591 all_nil)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_64881703735777 : IsPrime 64881703735777 :=
  pocklington 64881703735777 5 46 [2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 927093389]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_3 (all_cons pr_3 (all_cons pr_3 (all_cons pr_3 (all_cons pr_3 (all_cons pr_927093389 all_nil)))))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_467 : IsPrime 467 := prime_of_trial 467 22 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_31 : IsPrime 31 := prime_of_trial 31 6 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_16447 : IsPrime 16447 := prime_of_trial 16447 129 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_92691255082156974996979 : IsPrime 92691255082156974996979 :=
  pocklington 92691255082156974996979 3 77 [2, 3, 31, 467, 16447, 64881703735777]
    (all_cons pr_2 (all_cons pr_3 (all_cons pr_31 (all_cons pr_467 (all_cons pr_16447 (all_cons pr_64881703735777 all_nil))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_15778400344354997994418419698270088123916926905054652752758194827714659 : IsPrime 15778400344354997994418419698270088123916926905054652752758194827714659 :=
  pocklington 15778400344354997994418419698270088123916926905054652752758194827714659 2 234 [2, 3, 53, 92691255082156974996979, 1125266252156850182658904441386709967]
    (all_cons pr_2 (all_cons pr_3 (all_cons pr_53 (all_cons pr_92691255082156974996979 (all_cons pr_1125266252156850182658904441386709967 all_nil)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_47 : IsPrime 47 := prime_of_trial 47 7 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_7577 : IsPrime 7577 := prime_of_trial 7577 88 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_9272813673901 : IsPrime 9272813673901 :=
  pocklington 9272813673901 2 44 [2, 2, 3, 5, 5, 7, 7577]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_5 (all_cons pr_5 (all_cons pr_7 (all_cons pr_7577 all_nil)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_1928745244171409 : IsPrime 1928745244171409 :=
  pocklington 1928745244171409 3 51 [2, 2, 2, 2, 13, 9272813673901]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_13 (all_cons pr_9272813673901 all_nil))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_941 : IsPrime 941 := prime_of_trial 941 31 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_7259797099061183477 : IsPrime 7259797099061183477 :=
  pocklington 7259797099061183477 2 63 [2, 2, 941, 1928745244171409]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_941 (all_cons pr_1928745244171409 all_nil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_2584487767265781317813 : IsPrime 2584487767265781317813 :=
  pocklington 2584487767265781317813 2 72 [2, 2, 89, 7259797099061183477]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_89 (all_cons pr_7259797099061183477 all_nil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_23 : IsPrime 23 := prime_of_trial 23 5 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem bls12_p_prime : IsPrime 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab :=
  pocklington 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab 2 381 [2, 3, 3, 11, 23, 47, 10177, 859267, 2584487767265781317813, 15778400344354997994418419698270088123916926905054652752758194827714659]
    (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_11 (all_cons pr_23 (all_cons pr_47 (all_cons pr_10177 (all_cons pr_859267 (all_cons pr_2584487767265781317813 (all_cons pr_15778400344354997994418419698270088123916926905054652752758194827714659 all_nil))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_13441 : IsPrime 13441 := prime_of_trial 13441 116 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_2657 : IsPrime 2657 := prime_of_trial 2657 52 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_4423 : IsPrime 4423 := prime_of_trial 4423 67 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_96557 : IsPrime 96557 := prime_of_trial 96557 311 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_41201 : IsPrime 41201 := prime_of_trial 41201 203 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_1627 : IsPrime 1627 := prime_of_trial 1627 41 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_255515944373312847190720520512484175977 : IsPrime 255515944373312847190720520512484175977 :=
  pocklington 255515944373312847190720520512484175977 3 128 [2, 2, 2, 7, 7, 11, 1627, 2657, 4423, 41201, 96557]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_7 (all_cons pr_7 (all_cons pr_11 (all_cons pr_1627 (all_cons pr_2657 (all_cons pr_4423 (all_cons pr_41201 (all_cons pr_96557 all_nil)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_7723 : IsPrime 7723 := prime_of_trial 7723 88 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_24809 : IsPrime 24809 := prime_of_trial 24809 158 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_2621 : IsPrime 2621 := prime_of_trial 2621 52 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_173378833005251801 : IsPrime 173378833005251801 :=
  pocklington 173378833005251801 6 58 [2, 2, 2, 5, 5, 2621, 24809]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_5 (all_cons pr_5 (all_cons pr_2621 (all_cons pr_24809 all_nil)))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_5323 : IsPrime 5323 := prime_of_trial 5323 73 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_22149492674086928081353 : IsPrime 22149492674086928081353 :=
  pocklington 22149492674086928081353 5 75 [2, 2, 2, 3, 5323, 173378833005251801]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_5323 (all_cons pr_173378833005251801 all_nil))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_132896956044521568488119 : IsPrime 132896956044521568488119 :=
  pocklington 132896956044521568488119 6 77 [2, 3, 22149492674086928081353]
    (all_cons pr_2 (all_cons pr_3 (all_cons pr_22149492674086928081353 all_nil)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_205115282021455665897114700593932402728804164701536103180137503955397371 : IsPrime 205115282021455665897114700593932402728804164701536103180137503955397371 :=
  pocklington 205115282021455665897114700593932402728804164701536103180137503955397371 10 237 [2, 3, 5, 29, 29, 31, 7723, 132896956044521568488119, 255515944373312847190720520512484175977]
    (all_cons pr_2 (all_cons pr_3 (all_cons pr_5 (all_cons pr_29 (all_cons pr_29 (all_cons pr_31 (all_cons pr_7723 (all_cons pr_132896956044521568488119 (all_cons pr_255515944373312847190720520512484175977 all_nil)))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem secp256k1_p_prime : IsPrime 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f :=
  pocklington 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffefffffc2f 3 256 [2, 3, 7, 13441, 205115282021455665897114700593932402728804164701536103180137503955397371]
    (all_cons pr_2 (all_cons pr_3 (all_cons pr_7 (all_cons pr_13441 (all_cons pr_205115282021455665897114700593932402728804164701536103180137503955397371 all_nil)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_257 : IsPrime 257 := prime_of_trial 257 17 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_641 : IsPrime 641 := prime_of_trial 641 26 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_65537 : IsPrime 65537 := prime_of_trial 65537 257 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_2411 : IsPrime 2411 := prime_of_trial 2411 50 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_18169 : IsPrime 18169 := prime_of_trial 18169 135 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_78283 : IsPrime 78283 := prime_of_trial 78283 280 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_46076956964474543 : IsPrime 46076956964474543 :=
  pocklington 46076956964474543 5 56 [2, 23, 18169, 78283]
    (all_cons pr_2 (all_cons pr_23 (all_cons pr_18169 (all_cons pr_78283 all_nil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_197 : IsPrime 197 := prime_of_trial 197 15 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_173 : IsPrime 173 := prime_of_trial 173 14 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_66417393611 : IsPrime 66417393611 :=
  pocklington 66417393611 6 36 [2, 5, 53, 173, 197]
    (all_cons pr_2 (all_cons pr_5 (all_cons pr_53 (all_cons pr_173 (all_cons pr_197 all_nil)))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_11290956913871 : IsPrime 11290956913871 :=
  pocklington 11290956913871 13 44 [2, 5, 17, 66417393611]
    (all_cons pr_2 (all_cons pr_5 (all_cons pr_17 (all_cons pr_66417393611 all_nil))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_774023187263532362759620327192479577272145303 : IsPrime 774023187263532362759620327192479577272145303 :=
  pocklington 774023187263532362759620327192479577272145303 3 150 [2, 3, 3, 2411, 11290956913871, 46076956964474543]
    (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_2411 (all_cons pr_11290956913871 (all_cons pr_46076956964474543 all_nil))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_835945042244614951780389953367877943453916927241 : IsPrime 835945042244614951780389953367877943453916927241 :=
  pocklington 835945042244614951780389953367877943453916927241 11 160 [2, 2, 2, 3, 3, 3, 5, 774023187263532362759620327192479577272145303]
    (all_cons pr_2 (all_cons pr_2 (all_cons pr_2 (all_cons pr_3 (all_cons pr_3 (all_cons pr_3 (all_cons pr_5 (all_cons pr_774023187263532362759620327192479577272145303 all_nil))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_1531 : IsPrime 1531 := prime_of_trial 1531 40 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem pr_490463 : IsPrime 490463 := prime_of_trial 490463 701 (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem secp256r1_p_prime : IsPrime 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff :=
  pocklington 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff 6 256 [2, 3, 5, 5, 17, 257, 641, 1531, 65537, 490463, 835945042244614951780389953367877943453916927241]
    (all_cons pr_2 (all_cons pr_3 (all_cons pr_5 (all_cons pr_5 (all_cons pr_17 (all_cons pr_257 (all_cons pr_641 (all_cons pr_1531 (all_cons pr_65537 (all_cons pr_490463 (all_cons pr_835945042244614951780389953367877943453916927241 all_nil)))))))))))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Hyperdrive.PrecompileProof.Prime
