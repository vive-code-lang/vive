use std::hash::Hasher;

pub struct WordHash(u64);

impl Default for WordHash {
    fn default() -> Self {
        Self(14695981039346656037)
    }
}

impl Hasher for WordHash {
    fn write_u64(&mut self, word: u64) {
        self.0 = (self.0 ^ word).wrapping_mul(1099511628211);
    }

    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            self.write_u64(u64::from(byte));
        }
    }

    fn finish(&self) -> u64 {
        let h = (self.0 ^ (self.0 >> 30)).wrapping_mul(13787848793156543929);
        let h = (h ^ (h >> 27)).wrapping_mul(10723151780598845931);
        h ^ (h >> 31)
    }
}
