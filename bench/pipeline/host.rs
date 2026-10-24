use std::{borrow::BorrowMut, env, error::Error, ffi::OsStr, fs, io::{self, Write},
          mem::MaybeUninit, thread, time::Instant};

extern "C" {
    fn colang_index(src: *const u8, n: usize, slots: *mut usize, capacity: usize,
                    written: &mut usize, offset: &mut usize) -> u32;
}

struct Job<'a> {
    input: &'a [u8],
    slots: &'a mut [MaybeUninit<usize>],
    written: usize,
    offset: usize,
    status: u32,
}

fn process<'a>(jobs: &mut [impl BorrowMut<Job<'a>>], passes: usize) {
    for _ in 0..passes {
        for job in &mut *jobs {
            let j = job.borrow_mut();
            // Each worker owns its slots and result fields. The kernel initializes
            // slots[..written] and reports an offset within the borrowed packet.
            j.status = unsafe {
                colang_index(j.input.as_ptr(), j.input.len(), j.slots.as_mut_ptr().cast(),
                             j.slots.len(), &mut j.written, &mut j.offset)
            };
        }
    }
}

fn positive(arg: &OsStr) -> Result<usize, &'static str> {
    arg.to_str().filter(|s| s.bytes().all(|c| c.is_ascii_digit()))
        .and_then(|s| s.parse().ok()).filter(|&n| n > 0)
        .ok_or("expected a positive integer")
}

fn word(input: &mut &[u8]) -> Result<usize, &'static str> {
    let (bytes, rest) = input.split_first_chunk().ok_or("truncated batch header")?;
    *input = rest;
    Ok(u32::from_le_bytes(*bytes) as usize)
}

fn main() -> Result<(), Box<dyn Error>> {
    let args: Vec<_> = env::args_os().collect();
    let [_, input_path, output_path, workers, passes] = args.as_slice() else {
        return Err("usage: indexer INPUT OUTPUT WORKERS PASSES".into());
    };
    let (workers, passes) = (positive(workers)?, positive(passes)?);
    let image = fs::read(input_path)?;
    let mut input = image.as_slice();
    let count = word(&mut input)?;
    let calls = count.checked_mul(passes).ok_or("call count overflow")?;
    let mut specs = Vec::with_capacity(count);
    let mut slots = 0;
    for _ in 0..count {
        let n = word(&mut input)?;
        let capacity = word(&mut input)?;
        specs.push((input.split_off(..n).ok_or("truncated packet")?, capacity));
        slots += capacity;
    }
    if !input.is_empty() { return Err("bytes after last packet".into()); }
    let mut scratch = Vec::<usize>::with_capacity(slots);
    let mut remaining = scratch.spare_capacity_mut();
    let mut jobs: Vec<_> = specs.into_iter().map(|(input, cap)| Job {
        input, slots: remaining.split_off_mut(..cap).unwrap(), written: 0, offset: 0, status: 0,
    }).collect();

    let elapsed = if workers == 1 {
        let start = Instant::now();
        process(&mut jobs, passes);
        start.elapsed()
    } else {
        let mut lanes: Vec<_> = (0..workers).map(|_| Vec::with_capacity(count.div_ceil(workers))).collect();
        for (i, job) in jobs.iter_mut().enumerate() { lanes[i % workers].push(job); }
        let start = Instant::now();
        thread::scope(|s| -> io::Result<()> {
            let (main, children) = lanes.split_first_mut().unwrap();
            for lane in children {
                thread::Builder::new().spawn_scoped(s, move || process(lane, passes))?;
            }
            process(main, passes);
            Ok(())
        })?;
        start.elapsed()
    };

    let entries: usize = jobs.iter().map(|j| j.written).sum();
    let mut output = Vec::with_capacity(4 * (1 + 3 * count + entries));
    let mut put = |word: u32| output.extend_from_slice(&word.to_le_bytes());
    put(count as u32);
    for job in jobs {
        put(job.status);
        put(job.written as u32);
        put(job.offset as u32);
        for slot in &job.slots[..job.written] {
            // colang_index initialized this prefix.
            put(unsafe { slot.assume_init() } as u32);
        }
    }
    fs::write(output_path, output)?;
    let mut stdout = io::stdout().lock();
    writeln!(stdout, "{} {calls} {entries}", elapsed.as_nanos())?;
    Ok(stdout.flush()?)
}
