// Fused binary32 FFmpeg Sobel byte row, with the same prepared row ABI.
fn clip(value: f32, unsigned_lane: bool) -> u8 {
    let bits = value.to_bits();
    if bits >= 0x8000_0000 {
        return if bits >= 0xbf80_0000 && unsigned_lane { 255 } else { 0 };
    }
    if bits >= 0x4f00_0000 { return if unsigned_lane { 255 } else { 0 }; }
    (value as u32).min(255) as u8
}

#[no_mangle]
pub unsafe extern "C" fn vive_sobel_icl_fma(top: *const u8, nt: usize, mid: *const u8, nm: usize,
    bottom: *const u8, nb: usize, dst: *mut u8, nd: usize, left: usize, center: usize,
    right: usize, scale_bits: u64, bias_bits: u64) -> bool {
    let outer = left.max(center).max(right);
    let inner = left.max(right);
    let n = nd.min(nt.saturating_sub(outer)).min(nb.saturating_sub(outer)).min(nm.saturating_sub(inner));
    let scale = f32::from_bits(scale_bits as u32);
    let bias = f32::from_bits(bias_bits as u32);
    for i in 0..n {
        let a = *top.add(i+left) as i32;
        let b = *top.add(i+center) as i32;
        let c = *top.add(i+right) as i32;
        let d = *mid.add(i+left) as i32;
        let f = *mid.add(i+right) as i32;
        let g = *bottom.add(i+left) as i32;
        let h = *bottom.add(i+center) as i32;
        let corner = *bottom.add(i+right) as i32 - a;
        let x = (2*(h-b) + corner + g-c).unsigned_abs() as f32;
        let y = (2*(f-d) + corner - g+c).unsigned_abs() as f32;
        let magnitude = y.mul_add(y,x*x).sqrt();
        *dst.add(i) = clip(magnitude.mul_add(scale,bias), i < (nd & !15));
    }
    n == nd
}
