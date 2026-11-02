#[cfg(all(feature = "safe-encode", feature = "safe-decode"))]
pub(crate) struct PrefixSink {
    bytes: Vec<u8>,
    limit: usize,
}

#[cfg(all(feature = "safe-encode", feature = "safe-decode"))]
impl PrefixSink {
    pub(crate) fn new(limit: usize) -> Self {
        Self { bytes: Vec::with_capacity(limit), limit }
    }

    pub(crate) fn finish(self) -> Vec<u8> {
        self.bytes
    }
}

#[cfg(all(feature = "safe-encode", feature = "safe-decode"))]
impl Sink for PrefixSink {
    #[inline]
    fn byte_at(&mut self, pos: usize) -> u8 { self.bytes[pos] }
    #[inline]
    fn push(&mut self, byte: u8) { self.bytes.push(byte); }
    #[inline]
    fn pos(&self) -> usize { self.bytes.len() }
    #[inline]
    fn capacity(&self) -> usize { self.limit }
    #[inline]
    fn extend_with_fill(&mut self, byte: u8, len: usize) {
        self.bytes.resize(self.bytes.len() + len, byte);
    }
    #[inline]
    fn extend_from_slice(&mut self, data: &[u8]) { self.bytes.extend_from_slice(data); }
    #[inline]
    fn extend_from_slice_wild(&mut self, data: &[u8], copy_len: usize) {
        self.bytes.extend_from_slice(&data[..copy_len]);
    }
    #[inline]
    fn extend_from_within(&mut self, start: usize, _wild_len: usize, copy_len: usize) {
        self.bytes.extend_from_within(start..start + copy_len);
    }
    #[inline]
    fn extend_from_within_overlapping(&mut self, start: usize, num_bytes: usize) {
        MATCH_BODY
    }
}
