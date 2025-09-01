use ciborium::{de::from_reader, ser::into_writer};
use serde::{Deserialize, Serialize};
use wasm_minimal_protocol::*;

use std::ops::{Add, Sub};

use crypto_bigint::{Encoding, NonZero, U64, Zero};
use sha2::{Digest, Sha256};

pub const PRIME_MODULUS: NonZero<U64> = U64::from_u64(9157).to_nz().expect("Modulus is non zero");

pub const G: U64 = U64::from_u64(764);
pub const H: U64 = U64::from_u64(1234);

#[derive(Clone, Copy, Debug, Serialize, Deserialize)]
pub struct Commitment {
    secret: U64,
    blinding: U64,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug, Serialize, Deserialize)]
pub struct CommitmentValue(pub U64);

impl Commitment {
    // pub fn commit(secret: u64) -> Self {
    //     Self {
    //         secret: U64::from_u64(secret),
    //         blinding: U64::random(&mut OsRng) % PRIME_MODULUS,
    //     }
    // }
    pub fn commit_with_blinding(secret: u64, blinding: U64) -> Self {
        Self {
            secret: U64::from_u64(secret) % PRIME_MODULUS,
            blinding: blinding % PRIME_MODULUS,
        }
    }
    pub fn value(&self) -> CommitmentValue {
        let c = G.mul_mod(&self.secret, &PRIME_MODULUS) % PRIME_MODULUS;
        let h = H.mul_mod(&self.blinding, &PRIME_MODULUS) % PRIME_MODULUS;
        CommitmentValue(c.add_mod(&h, &PRIME_MODULUS) % PRIME_MODULUS)
    }
    pub fn value_to_base(&self, g: U64, h: U64) -> CommitmentValue {
        let c = g.mul_mod(&self.secret, &PRIME_MODULUS) % PRIME_MODULUS;
        let h = h.mul_mod(&self.blinding, &PRIME_MODULUS) % PRIME_MODULUS;
        CommitmentValue(c.add_mod(&h, &PRIME_MODULUS) % PRIME_MODULUS)
    }
    pub fn blinding(&self) -> U64 {
        self.blinding
    }
    pub fn secret(&self) -> U64 {
        self.secret
    }

    pub fn prove_knowledge_square(
        &self,
        other: Commitment,
        a1: u64,
        r1: u64,
        r2: u64,
    ) -> (SchnorrSignature, SchnorrSignature) {
        let sec = self.secret().as_limbs()[0].0;
        let new_r = self.secret().mul_mod(&self.blinding, &PRIME_MODULUS);
        let new_other = Commitment::commit_with_blinding(
            sec as u64,
            other.blinding.sub_mod(&new_r, &PRIME_MODULUS),
        );

        let c1 = Commitment::commit_with_blinding(a1, U64::from_u64(r1));
        let new_r2 = U64::from_u64(r2).sub_mod(
            &c1.secret().mul_mod(&c1.blinding(), &PRIME_MODULUS),
            &PRIME_MODULUS,
        ) % PRIME_MODULUS;
        let c2 = Commitment::commit_with_blinding(a1, new_r2);

        //PHASE2 Schnorr
        // use the random bytes of the commitments for a challenge
        let mut hasher = Sha256::new();
        hasher.update(self.value().0.to_be_bytes());
        hasher.update(new_other.value_to_base(self.value().0, H).0.to_be_bytes());
        hasher.update(c1.value().0.to_be_bytes());
        hasher.update(c2.value_to_base(self.value().0, H).0.to_be_bytes());
        let challenge = hasher.finalize().to_vec();
        let mut bs = [0u8; 8];
        bs.copy_from_slice(&challenge[..8]);
        let challenge = u64::from_be_bytes(bs) % 9157;

        // PHASE3 Schnorr
        let sx1_inv =
            U64::from_u64(challenge).mul_mod(&self.secret, &PRIME_MODULUS) % PRIME_MODULUS;
        let sx1 = U64::from_u64(a1).sub_mod(&sx1_inv, &PRIME_MODULUS) % PRIME_MODULUS;
        let sr1_inv =
            U64::from_u64(challenge).mul_mod(&self.blinding, &PRIME_MODULUS) % PRIME_MODULUS;
        let sr1 = U64::from_u64(r1).sub_mod(&sr1_inv, &PRIME_MODULUS) % PRIME_MODULUS;

        let sr2_inv = U64::from_u64(challenge).mul_mod(&new_other.blinding(), &PRIME_MODULUS);
        let sr2 = new_r2.sub_mod(&sr2_inv, &PRIME_MODULUS);

        (
            SchnorrSignature {
                challenge,
                sx: sx1,
                sr: sr1,
                orig_commitment: self.value(),
                proof_base: c1.value(),
            },
            SchnorrSignature {
                challenge,
                sx: sx1,
                sr: sr2,
                orig_commitment: other.value(),
                proof_base: c2.value_to_base(self.value().0, H),
            },
        )
    }

    pub fn prove_knowledge(&self, a1: u64, r1: u64) -> SchnorrSignature {
        //PHASE1 Schnorr
        let c1 = Commitment::commit_with_blinding(a1, U64::from_u64(r1));

        //PHASE 2 Schnorr
        let mut hasher = Sha256::new();
        hasher.update(self.value().0.to_be_bytes());
        hasher.update(c1.value().0.to_be_bytes());

        let challenge = hasher.finalize().to_vec();
        let mut bs = [0u8; 8];
        bs.copy_from_slice(&challenge[..8]);
        let challenge = u64::from_be_bytes(bs) % 9157;

        //PHASE 3 Schnorr
        let sx1_inv =
            U64::from_u64(challenge).mul_mod(&self.secret, &PRIME_MODULUS) % PRIME_MODULUS;
        let sx1 = U64::from_u64(a1).sub_mod(&sx1_inv, &PRIME_MODULUS) % PRIME_MODULUS;
        let sr1_inv =
            U64::from_u64(challenge).mul_mod(&self.blinding, &PRIME_MODULUS) % PRIME_MODULUS;
        let sr1 = U64::from_u64(r1).sub_mod(&sr1_inv, &PRIME_MODULUS) % PRIME_MODULUS;

        SchnorrSignature {
            challenge,
            sx: sx1,
            sr: sr1,
            orig_commitment: self.value(),
            proof_base: c1.value(),
        }
    }
    pub fn prove_knowledge_rel<Relation>(
        &self,
        other: Commitment,
        relation: Relation,
        a1: u64,
        r1: u64,
    ) -> (SchnorrSignature, SchnorrSignature)
    where
        Relation: Fn(u64) -> u64,
    {
        //PHASE1 Schnorr

        let a2 = relation(a1);
        let r2 = relation(r1);
        let c1 = Commitment::commit_with_blinding(a1, U64::from_u64(r1));
        let c2 = Commitment::commit_with_blinding(a2, U64::from_u64(r2));

        //PHASE2 Schnorr
        // use the random bytes of the commitments for a challenge
        let mut hasher = Sha256::new();
        hasher.update(self.value().0.to_be_bytes());
        hasher.update(other.value().0.to_be_bytes());
        hasher.update(c1.value().0.to_be_bytes());
        hasher.update(c2.value().0.to_be_bytes());
        let challenge = hasher.finalize().to_vec();
        let mut bs = [0u8; 8];
        bs.copy_from_slice(&challenge[..8]);
        let challenge = u64::from_be_bytes(bs) % 9157;

        // PHASE3 Schnorr
        let sx1_inv =
            U64::from_u64(challenge).mul_mod(&self.secret, &PRIME_MODULUS) % PRIME_MODULUS;
        let sx1 = U64::from_u64(a1).sub_mod(&sx1_inv, &PRIME_MODULUS) % PRIME_MODULUS;
        let sr1_inv =
            U64::from_u64(challenge).mul_mod(&self.blinding, &PRIME_MODULUS) % PRIME_MODULUS;
        let sr1 = U64::from_u64(r1).sub_mod(&sr1_inv, &PRIME_MODULUS) % PRIME_MODULUS;

        let sx2_inv = U64::from_u64(challenge).mul_mod(&other.secret(), &PRIME_MODULUS);
        let sx2 = U64::from_u64(a2).sub_mod(&sx2_inv, &PRIME_MODULUS);
        let sr2_inv = U64::from_u64(challenge).mul_mod(&other.blinding(), &PRIME_MODULUS);
        let sr2 = U64::from_u64(r2).sub_mod(&sr2_inv, &PRIME_MODULUS);

        (
            SchnorrSignature {
                challenge,
                sx: sx1,
                sr: sr1,
                orig_commitment: self.value(),
                proof_base: c1.value(),
            },
            SchnorrSignature {
                challenge,
                sx: sx2,
                sr: sr2,
                orig_commitment: other.value(),
                proof_base: c2.value(),
            },
        )
    }
}
#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Serialize, Deserialize)]
pub struct SquaredProof {
    pub signature1: SchnorrSignature,
    pub signature2: SchnorrSignature,
}

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Serialize, Deserialize)]
pub struct SchnorrSignature {
    pub challenge: u64,
    pub sx: U64,
    pub sr: U64,
    pub orig_commitment: CommitmentValue,
    pub proof_base: CommitmentValue,
}

impl SchnorrSignature {
    pub fn verify_pok_square(&self, other: SchnorrSignature) -> bool {
        let mut hasher = Sha256::new();
        hasher.update(self.orig_commitment.0.to_be_bytes());
        hasher.update(other.orig_commitment.0.to_be_bytes());
        hasher.update(self.proof_base.0.to_be_bytes());
        hasher.update(other.proof_base.0.to_be_bytes());
        let challenge = hasher.finalize().to_vec();
        let mut bs = [0u8; 8];
        bs.copy_from_slice(&challenge[..8]);
        let challenge = u64::from_be_bytes(bs) % 9157;

        if self.challenge != other.challenge || self.challenge != challenge {
            return false;
        }

        let c1_prime = self
            .sx
            .mul_mod(&G, &PRIME_MODULUS)
            .add_mod(&self.sr.mul_mod(&H, &PRIME_MODULUS), &PRIME_MODULUS)
            .add_mod(
                &U64::from_u64(challenge).mul_mod(&self.orig_commitment.0, &PRIME_MODULUS),
                &PRIME_MODULUS,
            )
            % PRIME_MODULUS;

        let c2_prime = other
            .sx
            .mul_mod(&self.orig_commitment.0, &PRIME_MODULUS)
            .add_mod(&other.sr.mul_mod(&H, &PRIME_MODULUS), &PRIME_MODULUS)
            .add_mod(
                &U64::from_u64(challenge).mul_mod(&other.orig_commitment.0, &PRIME_MODULUS),
                &PRIME_MODULUS,
            )
            % PRIME_MODULUS;
        if c1_prime != self.proof_base.0 {
            return false;
        }

        if c2_prime != other.proof_base.0 {
            return false;
        }
        true
    }
    pub fn verify_pok_rel<Relation>(&self, other: &SchnorrSignature, relation: Relation) -> bool
    where
        Relation: Fn(U64) -> U64,
    {
        let mut hasher = Sha256::new();
        hasher.update(self.orig_commitment.0.to_be_bytes());
        hasher.update(other.orig_commitment.0.to_be_bytes());
        hasher.update(self.proof_base.0.to_be_bytes());
        hasher.update(other.proof_base.0.to_be_bytes());
        let challenge = hasher.finalize().to_vec();
        let mut bs = [0u8; 8];
        bs.copy_from_slice(&challenge[..8]);
        let challenge = u64::from_be_bytes(bs) % 9157;

        if self.challenge != other.challenge || self.challenge != challenge {
            return false;
        }

        let c1_prime = self
            .sx
            .mul_mod(&G, &PRIME_MODULUS)
            .add_mod(&self.sr.mul_mod(&H, &PRIME_MODULUS), &PRIME_MODULUS)
            .add_mod(
                &U64::from_u64(challenge).mul_mod(&self.orig_commitment.0, &PRIME_MODULUS),
                &PRIME_MODULUS,
            )
            % PRIME_MODULUS;

        let c2_prime = other
            .sx
            .mul_mod(&G, &PRIME_MODULUS)
            .add_mod(&other.sr.mul_mod(&H, &PRIME_MODULUS), &PRIME_MODULUS)
            .add_mod(
                &U64::from_u64(challenge).mul_mod(&other.orig_commitment.0, &PRIME_MODULUS),
                &PRIME_MODULUS,
            )
            % PRIME_MODULUS;
        if c1_prime != self.proof_base.0 {
            return false;
        }
        if c2_prime != other.proof_base.0 {
            return false;
        }

        let res = other.sx.sub_mod(&relation(self.sx), &PRIME_MODULUS) % PRIME_MODULUS;
        return res.is_zero().into();
    }
    pub fn verify_pok(&self) -> bool {
        let mut hasher = Sha256::new();
        hasher.update(self.orig_commitment.0.to_be_bytes());
        hasher.update(self.proof_base.0.to_be_bytes());

        let challenge = hasher.finalize().to_vec();
        let mut bs = [0u8; 8];
        bs.copy_from_slice(&challenge[..8]);
        let challenge = u64::from_be_bytes(bs) % 9157;

        if self.challenge != challenge {
            return false;
        }

        let c1_prime = self
            .sx
            .mul_mod(&G, &PRIME_MODULUS)
            .add_mod(&self.sr.mul_mod(&H, &PRIME_MODULUS), &PRIME_MODULUS)
            .add_mod(
                &U64::from_u64(challenge).mul_mod(&self.orig_commitment.0, &PRIME_MODULUS),
                &PRIME_MODULUS,
            )
            % PRIME_MODULUS;

        if c1_prime != self.proof_base.0 {
            return false;
        }
        true
    }
}

impl Add for Commitment {
    type Output = Commitment;

    fn add(self, rhs: Self) -> Self::Output {
        Commitment {
            secret: self.secret.add_mod(&rhs.secret, &PRIME_MODULUS) % PRIME_MODULUS,
            blinding: self.blinding.add_mod(&rhs.blinding, &PRIME_MODULUS) % PRIME_MODULUS,
        }
    }
}
impl Sub for Commitment {
    type Output = Commitment;

    fn sub(self, rhs: Self) -> Self::Output {
        Commitment {
            secret: self.secret.sub_mod(&rhs.secret, &PRIME_MODULUS) % PRIME_MODULUS,
            blinding: self.blinding.sub_mod(&rhs.blinding, &PRIME_MODULUS) % PRIME_MODULUS,
        }
    }
}

impl Add for CommitmentValue {
    type Output = CommitmentValue;

    fn add(self, rhs: Self) -> Self::Output {
        CommitmentValue(self.0.add_mod(&rhs.0, &PRIME_MODULUS) % PRIME_MODULUS)
    }
}

initiate_protocol!();

#[wasm_func]
fn commit_with_blinding(val: &[u8], blinding: &[u8]) -> Vec<u8> {
    let mut val_bytes = [0u8; 8];
    val_bytes.copy_from_slice(&val[..8]);
    let secret = u64::from_be_bytes(val_bytes);

    let mut blinding_bytes = [0u8; 8];
    blinding_bytes.copy_from_slice(&blinding[..8]);
    let blinding = u64::from_be_bytes(blinding_bytes);
    let c = Commitment::commit_with_blinding(secret, U64::from_u64(blinding));
    let mut out = Vec::new();
    into_writer(&c, &mut out).unwrap();
    out
}
#[wasm_func]
fn commitment_value(val: &[u8]) -> Vec<u8> {
    let args: Commitment = from_reader(val).unwrap();
    args.value().0.as_limbs()[0].to_be_bytes().to_vec()
}
#[wasm_func]
fn commitment_secret(val: &[u8]) -> Vec<u8> {
    let args: Commitment = from_reader(val).unwrap();
    args.secret().as_limbs()[0].to_be_bytes().to_vec()
}

#[wasm_func]
fn prove_knowledge(commitment: &[u8], a: &[u8], r: &[u8]) -> Vec<u8> {
    let mut val_bytes = [0u8; 8];
    val_bytes.copy_from_slice(&a[..8]);
    let a = u64::from_be_bytes(val_bytes);

    let mut blinding_bytes = [0u8; 8];
    blinding_bytes.copy_from_slice(&r[..8]);
    let r = u64::from_be_bytes(blinding_bytes);

    let commitment: Commitment = from_reader(commitment).unwrap();
    let signature = commitment.prove_knowledge(a, r);
    let mut out = Vec::new();
    into_writer(&signature, &mut out).unwrap();
    out
}
#[wasm_func]
fn verify_knowledge(schnorr_signature: &[u8]) -> Vec<u8> {
    let signature: SchnorrSignature = from_reader(schnorr_signature).unwrap();
    if signature.verify_pok() {
        vec![1]
    } else {
        vec![0]
    }
}

#[wasm_func]
fn prove_knowledge_square(
    commitment: &[u8],
    commitment_squared: &[u8],
    a: &[u8],
    r1: &[u8],
    r2: &[u8],
) -> Vec<u8> {
    let mut val_bytes = [0u8; 8];
    val_bytes.copy_from_slice(&a[..8]);
    let a = u64::from_be_bytes(val_bytes);

    let mut r1_bytes = [0u8; 8];
    r1_bytes.copy_from_slice(&r1[..8]);
    let r1 = u64::from_be_bytes(r1_bytes);

    let mut r2_bytes = [0u8; 8];
    r2_bytes.copy_from_slice(&r2[..8]);
    let r2 = u64::from_be_bytes(r2_bytes);

    let Ok(commitment) = from_reader::<Commitment, _>(commitment) else {
        return vec![0, 0, 0];
    };
    let Ok(commitment_squared) = from_reader::<Commitment, _>(commitment_squared) else {
        return vec![0, 0, 1];
    };
    let signature = commitment.prove_knowledge_square(commitment_squared, a, r1, r2);
    let signature = SquaredProof {
        signature1: signature.0,
        signature2: signature.1,
    };
    let mut out = Vec::new();
    let Ok(_) = into_writer(&signature, &mut out) else {
        return vec![0, 0, 2];
    };
    out
}
#[wasm_func]
fn verify_knowledge_square(squared_proof: &[u8]) -> Vec<u8> {
    let signature: SquaredProof = from_reader(squared_proof).unwrap();
    if signature.signature1.verify_pok_square(signature.signature2) {
        vec![1]
    } else {
        vec![0]
    }
}

#[cfg(test)]
mod tests {
    use crypto_bigint::U64;
    use wasm_minimal_protocol::wasm_func;

    use crate::{Commitment, PRIME_MODULUS};

    #[test]
    fn test_relation() {
        let c1 = Commitment::commit_with_blinding(13, U64::from_u64(1276));
        let c2 = Commitment::commit_with_blinding(13 * 13, U64::from_u64(12));
        let (s1, s2) = c1.prove_knowledge_rel(c2, |a| (13 * a) % 9157, 86, 192);

        assert!(s1.verify_pok_rel(&s2, |a| U64::from_u8(13).mul_mod(&a, &PRIME_MODULUS)));
    }
    #[test]
    fn test_pok() {
        let c1 = Commitment::commit_with_blinding(13, U64::from_u64(1276));

        let s1 = c1.prove_knowledge(86, 192);

        assert!(s1.verify_pok());
    }
    #[test]
    fn test_square() {
        let c1 = Commitment::commit_with_blinding(13, U64::from_u64(1276));
        let c2 = Commitment::commit_with_blinding(13 * 13, U64::from_u64(12));
        let (s1, s2) = c1.prove_knowledge_square(c2, 86, 192, 98);

        assert!(s1.verify_pok_square(s2));
    }
    #[test]
    fn test_age_verification() {
        let my_age = 28;
        let threshold = 18;

        let commitment = Commitment::commit_with_blinding(my_age, U64::from_u64(4 * 234));
        let threshold_com = Commitment::commit_with_blinding(threshold, U64::from_u64(0));

        let limit_com = commitment - threshold_com;
        let limit_num = my_age - threshold;
        let mut four_squares = vec![];
        'outer: for a in 0..=limit_num {
            for b in 0..=limit_num {
                for c in 0..=limit_num {
                    for d in 0..=limit_num {
                        if a.pow(2) + b.pow(2) + c.pow(2) + d.pow(2) == limit_num {
                            four_squares = vec![a, b, c, d];
                            break 'outer;
                        }
                    }
                }
            }
        }

        let mut val_coms = vec![];
        let mut square_coms = vec![];
        let mut squared_com = Commitment::commit_with_blinding(0, U64::from_u64(0));
        for val in &four_squares {
            let val_com = Commitment::commit_with_blinding(*val, U64::from_u64(173));
            val_coms.push(val_com);
            let squared = Commitment::commit_with_blinding(val.pow(2), U64::from_u64(234));
            squared_com = squared_com + squared;
            square_coms.push(squared);
            let squared_proof = val_com.prove_knowledge_square(squared, 111, 283, 1098);
            assert!(squared_proof.0.verify_pok_square(squared_proof.1));
        }

        println!("{}", squared_com.value().0);
        println!("{}", limit_com.value().0);
        assert_eq!(squared_com.value().0, limit_com.value().0);
    }
}
