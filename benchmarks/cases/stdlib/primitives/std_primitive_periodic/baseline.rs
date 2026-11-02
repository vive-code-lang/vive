mod views;

#[no_mangle]
pub unsafe extern "C" fn rust_periodic(src: *const u8, n: usize, dst: *mut u8, cap: usize,
                                       mode: u64, start: usize, stop: usize, out: *mut u64) -> bool {
    if !views::admit([views::read(src,n),views::write(dst,cap),views::out(out)]) { return false; }
    let src = views::bytes(src,n); let dst = std::slice::from_raw_parts_mut(dst,cap);
    let mut i = if mode == 0 || mode == 2 {start} else {0}; let mut sum = 0;
    while i < stop {
        match mode {
            0 => {
                i += 3; let j = i&3;
                let (Some(&x),Some(slot)) = (src.get(j),dst.get_mut(j)) else { return false; };
                *slot = x; sum += u64::from(x);
            },
            1 => {
                let Some(&x) = src.get(i) else { return false; };
                let digit = x&7;
                let mapped = (if digit > 3 {12^digit} else {digit+80}) + (i&3) as u8;
                if digit == 2 { let Some(last) = dst.get_mut(stop) else { return false; }; *last = mapped; }
                let Some(slot) = dst.get_mut(i) else { return false; };
                *slot = mapped; i += 1;
            },
            _ => {
                let j = i>>1;
                let (Some(&x),Some(slot)) = (src.get(j),dst.get_mut(i)) else { return false; };
                let value = if mode == 2 {u64::from(x)} else if j+1 >= (if start == 0 {n} else {start}) {
                    u64::from(x^99)
                } else { u64::from(x)+1 };
                let value = value + (i&3) as u64;
                *slot = value as u8; sum += value; i += 3;
            },
        }
    }
    *out = if mode == 0 || mode == 2 {sum} else {i as u64};
    true
}
