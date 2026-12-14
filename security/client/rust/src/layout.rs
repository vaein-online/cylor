use crate::error::require;
use crate::{Index, Number};

/// Sizes and address geometry derived from a structurally valid v3 public key.
/// Only the native verifier can authenticate the bytes at an address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Layout {
    profile: u8,
    stride: usize,
    signature_len: usize,
}

impl Layout {
    /// Check the version, profile-dependent key length and every XMSS identifier.
    pub fn from_key(key: &[u8]) -> crate::Result<Self> {
        require(key.len() >= 5 && key[..4] == 3u32.to_be_bytes())?;
        let profile = key[4];
        let width = 1usize << (9 + (profile & 15));
        let (height, oid) = match width.ilog2() {
            20.. => (20, 6u32),
            16.. => (16, 5),
            _ => (10, 4),
        };
        let blocks = width.div_ceil(1 << height);
        let descriptor = 64 + 132 * blocks;
        require(key.len() == 69 + descriptor)?;
        for block in key[133..].chunks_exact(132) {
            require(block[..4] == oid.to_be_bytes())?;
        }

        // Each level carries the address digit, disclosure and XMSS signature.
        // Only non-leaf levels also carry the next descriptor.
        let depth = 1 + usize::from(profile >> 4);
        let xmss = 68 + 64 * (131 + height);
        let stride = 68 + xmss + descriptor;
        Ok(Self {
            profile,
            stride,
            signature_len: 1 + depth * stride - descriptor,
        })
    }

    pub fn profile(self) -> u8 {
        self.profile
    }

    pub fn depth(self) -> usize {
        1 + usize::from(self.profile >> 4)
    }

    pub fn width(self) -> u32 {
        1 << (9 + (self.profile & 15))
    }

    /// A count can reach 2^384 even though the final index is 2^384 - 1.
    pub fn capacity(self) -> Number {
        Number::power_of_two(self.width().ilog2() * self.depth() as u32)
    }

    pub fn signature_len(self) -> usize {
        self.signature_len
    }

    pub fn package_len(self) -> usize {
        112 + self.signature_len
    }

    pub fn skip_len(self) -> usize {
        4 * self.depth() + 64
    }

    /// Extract root-to-leaf digits from a full signature for reply checks.
    pub fn address(self, signature: &[u8]) -> Option<Vec<u32>> {
        if signature.len() != self.signature_len || signature[0] != self.profile {
            return None;
        }
        signature[1..]
            .chunks(self.stride)
            .map(|level| {
                let digit = u32::from_be_bytes(level.get(..4)?.try_into().ok()?);
                (digit < self.width()).then_some(digit)
            })
            .collect()
    }

    /// Extract the signing ordinal, which can exceed the publication index.
    pub fn ordinal(self, package: &[u8]) -> Option<Index> {
        let digits = self.address(package.get(112..)?)?;
        let mut ordinal = Index::default();
        for digit in digits {
            ordinal = (ordinal << self.width().ilog2()) | Index::try_from(digit).ok()?;
        }
        Some(ordinal)
    }
}
