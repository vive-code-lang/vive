#[repr(C)]
pub struct View { data: *mut u8, len: usize }

fn copy_between(buf: &mut [u8], mut i: u64, stop: u64, mut j: u64, side: u64) -> (u64,u64,u64,u64) {
    if side == 0 && i < stop && stop <= buf.len() as u64 && j <= buf.len() as u64 {
        let n = (stop-i) as usize;
        let src = i as usize;
        let dst = j as usize;
        if n >= 64 && n <= buf.len()-dst && dst > src && dst-src < n {
            let period = dst-src;
            if period == 1 {
                let first = buf[src];
                buf[dst..dst+n].fill(first);
            } else {
                buf.copy_within(src..dst,dst);
                let mut filled=period;
                while filled<n {
                    let take=filled.min(n-filled);
                    buf.copy_within(dst..dst+take,dst+filled);
                    filled+=take;
                }
            }
            return (stop,j+n as u64,buf[dst+n-1] as u64,0);
        }
    }
    let mut last = 51;
    let mut store_first = side != 0;
    while store_first || i < stop {
        if !store_first {
            let Some(&byte) = buf.get(i as usize) else { return (i,j,last,1) };
            last = byte as u64;
        }
        store_first = false;
        let Some(dst) = buf.get_mut(j as usize) else { return (i,j,last,2) };
        *dst = last as u8;
        i=i.wrapping_add(1);
        j=j.wrapping_add(1);
    }
    (i,j,last,0)
}

// The generated public wrapper has admitted the one mutable view and all four outputs.
#[no_mangle]
pub unsafe extern "C" fn control_worker(v: &View, first: &u64, stop: &u64, dest: &u64, side: &u64,
    read: &mut u64, written: &mut u64, last: &mut u64, status: &mut u64) -> bool {
    let buf = if v.len == 0 { &mut [] } else { unsafe { std::slice::from_raw_parts_mut(v.data,v.len) } };
    (*read,*written,*last,*status) = copy_between(buf,*first,*stop,*dest,*side);
    true
}
