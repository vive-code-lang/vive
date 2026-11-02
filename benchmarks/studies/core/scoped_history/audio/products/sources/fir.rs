use std::slice;

#[repr(C)]
pub struct ReadPlane { data: *const u8, len: usize }
#[repr(C)]
pub struct WritePlane { data: *mut u8, len: usize }

struct Filter {
    count: usize, taps: usize, stride: usize, phases: u64, phase: u64,
    fraction: u64, denominator: u64, whole: u64, remainder: u64, linear: bool,
}

impl Filter {
    fn spans_fit(&self, input: usize, bank: usize, output: usize, width: usize, logical: bool) -> bool {
        if self.count > output / width { return false; }
        if self.count == 0 { return true; }
        let consumed = |outputs: usize| {
            let n = outputs as u64;
            (self.phase + n * self.whole + (self.fraction + n * self.remainder) / self.denominator) / self.phases
        };
        consumed(self.count - 1) + self.taps as u64 <= (input / width) as u64 &&
            (logical || consumed(self.count) <= (input / width) as u64) &&
            (self.phases + self.linear as u64) * self.stride as u64 <= (bank / width) as u64
    }
}

#[inline(always)]
fn sample<const W: usize, const BE: bool>(bytes: &[u8]) -> i64 {
    if W == 2 {
        let pair = [bytes[0], bytes[1]];
        (if BE { i16::from_be_bytes(pair) } else { i16::from_le_bytes(pair) }) as i64
    } else {
        let word = [bytes[0], bytes[1], bytes[2], bytes[3]];
        (if BE { i32::from_be_bytes(word) } else { i32::from_le_bytes(word) }) as i64
    }
}

fn dot<const W: usize, const BE: bool>(data: &[u8], weights: &[u8]) -> i64 {
    let product = |a: &[u8], b: &[u8]| sample::<W, BE>(a) * sample::<W, BE>(b);
    let mut even: i64 = if W == 2 { 1 << 14 } else { 1 << 29 };
    let mut odd = 0i64;
    let mut x = data.chunks_exact(2 * W);
    let mut y = weights.chunks_exact(2 * W);
    for (a, b) in x.by_ref().zip(y.by_ref()) {
        even = even.wrapping_add(product(a, b));
        odd = odd.wrapping_add(product(&a[W..], &b[W..]));
    }
    if !x.remainder().is_empty() {
        even = even.wrapping_add(product(x.remainder(), y.remainder()));
    }
    if W == 2 { (even as i32 as i64) + (odd as i32 as i64) } else { even.wrapping_add(odd) }
}

fn filter<const W: usize, const BE: bool>(f: &Filter, input: &[u8], bank: &[u8], dst: &mut [u8]) -> (u64, u64, u64) {
    let mut consumed = f.phase / f.phases;
    let mut phase = f.phase % f.phases;
    let mut frac = f.fraction;
    let tap_bytes = f.taps * W;
    for out in dst[..f.count * W].chunks_exact_mut(W) {
        let start = consumed as usize * W;
        let samples = &input[start..start + tap_bytes];
        let row = phase as usize * f.stride * W;
        let first = dot::<W, BE>(samples, &bank[row..row + tap_bytes]);
        let value = if f.linear {
            let next = row + f.stride * W;
            let second = dot::<W, BE>(samples, &bank[next..next + tap_bytes]);
            if W == 2 {
                let delta = second.wrapping_sub(first) as i32 as i64;
                (first + delta * frac as i64 / f.denominator as i64) as i32 as i64
            } else {
                let step = second.wrapping_sub(first) / f.denominator as i64;
                first.wrapping_add(step.wrapping_mul(frac as i64))
            }
        } else { first };
        if W == 2 {
            let pcm = (value >> 15).clamp(i16::MIN as i64, i16::MAX as i64) as i16;
            out.copy_from_slice(&if BE { pcm.to_be_bytes() } else { pcm.to_le_bytes() });
        } else {
            let pcm = (value >> 30).clamp(i32::MIN as i64, i32::MAX as i64) as i32;
            out.copy_from_slice(&if BE { pcm.to_be_bytes() } else { pcm.to_le_bytes() });
        }
        frac += f.remainder;
        phase += f.whole;
        if frac >= f.denominator { frac -= f.denominator; phase += 1; }
        if phase >= f.phases { consumed += phase / f.phases; phase %= f.phases; }
    }
    (consumed, phase, frac)
}

// The shared Vive C entry checks all byte and result ranges before this ABI.
#[no_mangle]
pub unsafe extern "C" fn control_fir(input: ReadPlane, bank: ReadPlane, output: WritePlane,
    count: u64, taps: u64, stride: u64, phases: u64, phase: u64, fraction: u64,
    denominator: u64, step: u64, remainder: u64, linear: u64, big: u64, width: u64,
    logical: u64, used: &mut u64, next: &mut u64, tail: &mut u64) -> bool {
    let max = i32::MAX as u64;
    if !matches!(width, 2 | 4) || count > max || taps == 0 || taps > stride || stride > max ||
        phases == 0 || phases > max || phase > max || denominator > max || fraction >= denominator ||
        remainder >= denominator || step > max || linear > 1 || big > 1 || logical > 1 { return false; }
    let f = Filter { count: count as usize, taps: taps as usize, stride: stride as usize, phases, phase,
        fraction, denominator, whole: step, remainder, linear: linear != 0 };
    if !f.spans_fit(input.len, bank.len, output.len, width as usize, logical != 0) { return false; }
    let result = if count == 0 { (0, phase, fraction) } else {
        let src = slice::from_raw_parts(input.data, input.len);
        let coeff = slice::from_raw_parts(bank.data, bank.len);
        let dst = slice::from_raw_parts_mut(output.data, output.len);
        match (width, big) {
            (2, 0) => filter::<2, false>(&f, src, coeff, dst),
            (2, _) => filter::<2, true>(&f, src, coeff, dst),
            (4, 0) => filter::<4, false>(&f, src, coeff, dst),
            _ => filter::<4, true>(&f, src, coeff, dst),
        }
    };
    (*used, *next, *tail) = result;
    true
}
