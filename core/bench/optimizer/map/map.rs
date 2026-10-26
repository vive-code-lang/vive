// Control for bench/collections/map.vive with map_with_capacity(n). Each group
// has two metadata words and eight key/value pairs in the same zeroed owner.
// All metadata precedes the payload. Each group reserves room for six keys.
const ONES: u64 = 0x0101010101010101;
const HIGH: u64 = 0x8080808080808080;
const STRIDE: u64 = 11400714819323198485;

fn hash(mut key: u64) -> u64 {
    key = (key ^ (key >> 30)).wrapping_mul(13787848793156543929);
    key = (key ^ (key >> 27)).wrapping_mul(10723151780598845931);
    key ^ (key >> 31)
}

fn groups_for(capacity: usize) -> Result<usize, ()> {
    let mut groups = 1;
    while capacity > groups * 6 {
        if groups >= 1 << 56 {
            return Err(());
        }
        groups *= 2;
    }
    Ok(groups)
}

struct Map<'a> {
    data: &'a mut [u64],
    mask: usize,
    count: usize,
}

struct Found {
    group: usize,
    shift: u32,
    pos: usize,
    ctrl: u64,
}

impl Map<'_> {
    fn address(&self, group: usize, shift: u32) -> usize {
        (self.mask + 1) * 2 + group * 16 + (shift as usize >> 2)
    }

    fn seek(&self, encoded: u64) -> Result<Option<Found>, ()> {
        let tag = (encoded >> 57) + 128;
        let home = encoded as usize & self.mask;
        let mut group = home;
        loop {
            let ctrl = *self.data.get(2 * group).ok_or(())?;
            // Byte subtraction can flag a neighboring tag. Check the full encoded key.
            let bits = ctrl ^ (tag * ONES);
            let mut matches = bits.wrapping_sub(ONES) & !bits & HIGH;
            while matches != 0 {
                let shift = matches.trailing_zeros() & 56;
                let pos = self.address(group, shift);
                if *self.data.get(pos).ok_or(())? == encoded {
                    return Ok(Some(Found { group, shift, pos, ctrl }));
                }
                matches &= matches - 1;
            }
            if *self.data.get(2 * group + 1).ok_or(())? == 0 {
                return Ok(None);
            }
            group = (group + 1) & self.mask;
            if group == home {
                return Ok(None);
            }
        }
    }

    fn place(&mut self, encoded: u64, value: u64) -> Result<(), ()> {
        let tag = (encoded >> 57) + 128;
        let mut group = encoded as usize & self.mask;
        loop {
            let ctrl = self.data.get_mut(2 * group).ok_or(())?;
            let free = !*ctrl & HIGH;
            if free != 0 {
                let shift = free.trailing_zeros() & 56;
                *ctrl ^= tag << shift;
                let pos = self.address(group, shift);
                *self.data.get_mut(pos).ok_or(())? = encoded;
                *self.data.get_mut(pos + 1).ok_or(())? = value;
                return Ok(());
            }
            let displacements = self.data.get_mut(2 * group + 1).ok_or(())?;
            *displacements = displacements.wrapping_add(1);
            group = (group + 1) & self.mask;
        }
    }

    fn put(&mut self, key: u64, value: u64) -> Result<(), ()> {
        let encoded = hash(key);
        if let Some(found) = self.seek(encoded)? {
            *self.data.get_mut(found.pos + 1).ok_or(())? = value;
        } else {
            // The reserved workload cannot reach the library's growth path.
            if self.count >= (self.mask + 1) * 6 {
                return Err(());
            }
            self.place(encoded, value)?;
            self.count += 1;
        }
        Ok(())
    }

    fn get(&self, key: u64) -> Result<u64, ()> {
        let found = self.seek(hash(key))?.ok_or(())?;
        self.data.get(found.pos + 1).copied().ok_or(())
    }

    fn erase(&mut self, key: u64) -> Result<u64, ()> {
        let encoded = hash(key);
        let found = self.seek(encoded)?.ok_or(())?;
        let value = *self.data.get(found.pos + 1).ok_or(())?;
        let tag = (encoded >> 57) + 128;
        *self.data.get_mut(2 * found.group).ok_or(())? = found.ctrl ^ (tag << found.shift);
        let mut scan = encoded as usize & self.mask;
        while scan != found.group {
            let displacements = self.data.get_mut(2 * scan + 1).ok_or(())?;
            *displacements = displacements.wrapping_sub(1);
            scan = (scan + 1) & self.mask;
        }
        self.count -= 1;
        Ok(value)
    }
}

fn workload(map: &mut Map, n: usize) -> Result<u64, ()> {
    for i in 0..n as u64 {
        let key = i.wrapping_mul(STRIDE);
        map.put(key, key.wrapping_add(11))?;
    }
    let mut digest = 0u64;
    let mut state = 0usize;
    for _ in 0..n {
        state = (state * 5 + 1) & (n - 1);
        let key = (state as u64).wrapping_mul(STRIDE);
        let value = map.get(key)?;
        digest = digest.wrapping_mul(33).wrapping_add(value);
        map.put(key, value ^ 255)?;
    }
    for i in 0..n as u64 {
        let value = map.erase(i.wrapping_mul(STRIDE))?;
        digest = digest.wrapping_mul(33).wrapping_add(value);
    }
    Ok(digest)
}

extern "C" {
    fn matched_acquire(rows: *mut std::ffi::c_void, words: usize) -> *mut u64;
    fn matched_release(rows: *mut std::ffi::c_void);
}

#[no_mangle]
pub unsafe extern "C" fn matched_map(n: usize, rows: *mut std::ffi::c_void, out: *mut u64) -> bool {
    let Ok(groups) = groups_for(n) else { return false };
    let words = groups * 18;
    let cells = matched_acquire(rows, words);
    if cells.is_null() {
        return false;
    }
    // The C adapter selects one of the same two sizes as Vive. Its initialized
    // owner lends exactly this many zeroed words until matched_release.
    let data = std::slice::from_raw_parts_mut(cells, words);
    let result = workload(&mut Map { data, mask: groups - 1, count: 0 }, n);
    matched_release(rows);
    if let Ok(digest) = result {
        *out = digest;
        true
    } else {
        false
    }
}
