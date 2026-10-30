use std::{env, fs, io::{BufWriter, Write}, path::PathBuf};

unsafe extern "C" {
    fn vive_settled_words(input: *const u8, size: usize, output: *mut u8, capacity: usize,
                          n: u64, cut: u64, result: *mut u64) -> bool;
    fn settlement_begin(denial: i32, pf: u64, sf: u64);
    fn settlement_attempts() -> u32;
    fn settlement_live() -> u32;
    fn settlement_count(releasing: bool) -> u32;
    fn settlement_value(releasing: bool, i: u32) -> u64;
}

fn observed(releasing: bool) -> Vec<u64> {
    (0..unsafe { settlement_count(releasing) })
        .map(|i| unsafe { settlement_value(releasing, i) }).collect()
}

fn trial(input: &[u64], cut: usize, pf: u64, sf: u64, denial: i32)
    -> (u32, Vec<u64>, Vec<u64>, &'static str) {
    let mut output = vec![u64::MAX; input.len()];
    let mut result = u64::MAX;
    unsafe { settlement_begin(denial, pf, sf) };
    let ok = unsafe { vive_settled_words(input.as_ptr().cast(), input.len()*8, output.as_mut_ptr().cast(),
                                         input.len()*8, input.len() as u64, cut as u64, &mut result) };
    let attempts = unsafe { settlement_attempts() };
    assert_eq!(unsafe { settlement_live() }, 0);
    let projected = observed(false);
    let released = observed(true);
    if !ok {
        assert_eq!(denial, 0);
        assert!(projected.is_empty() && released.is_empty());
        return (attempts, projected, released, "setup-refused");
    }
    let suffix = &input[cut..];
    let denied = denial >= 0 && (denial as u32) < attempts;
    let expected_calls = if suffix.len() < 2 || denied && projected.is_empty() { 0 }
        else { suffix.len().min(pf as usize) };
    assert_eq!(projected, &suffix[..expected_calls]);
    let project_refused = pf as usize == expected_calls;
    let acquired = expected_calls - usize::from(project_refused);
    assert_eq!(released, suffix[..acquired].iter().rev().copied().collect::<Vec<_>>());
    let settlement_refused = sf as usize <= acquired;
    let sorted = !denied && !project_refused && !settlement_refused;
    assert_eq!(result, u64::from(sorted));
    let mut expected = input.to_vec();
    if sorted { expected[cut..].sort(); }
    assert_eq!(output, expected);
    (attempts, projected, released, if sorted { "sorted" } else { "sort-refused" })
}

fn main() {
    let report = PathBuf::from(env::args().nth(1).unwrap());
    let mut tape = BufWriter::new(fs::File::create(report.with_extension("tsv")).unwrap());
    writeln!(tape,"n\tshape\tcut\tprojection_refusal\tsettlement_refusal\tallocation_refusal\toutcome\tattempts\tprojected\tsettled").unwrap();
    let (mut cases, mut denials, mut settlements) = (0, 0, 0);
    for n in [0usize,1,2,7,17,65] {
        for shape in 0..5 {
            let input: Vec<u64> = (0..n as u64).map(|i| match shape {
                0 => i, 1 => u64::MAX-i, 2 => ((i*7)%11)<<56,
                3 => 3, _ => (i*71).rotate_right(9)^((i%3)<<54),
            }).collect();
            let mut cuts = vec![0, n/3, n]; cuts.sort_unstable(); cuts.dedup();
            for cut in cuts {
                for (pf,sf) in [(u64::MAX,u64::MAX),(1,u64::MAX),(3,u64::MAX),(u64::MAX,1),
                                (u64::MAX,3),(3,1)] {
                    let mut run = |denial| {
                        let (attempts, projected, released, outcome) = trial(&input,cut,pf,sf,denial);
                        writeln!(tape,"{n}\t{shape}\t{cut}\t{pf}\t{sf}\t{denial}\t{outcome}\t{attempts}\t{projected:?}\t{released:?}").unwrap();
                        settlements += released.len();
                        attempts
                    };
                    let attempts = run(-1);
                    cases += 1;
                    if pf == u64::MAX && sf == u64::MAX {
                        for i in 0..attempts { run(i as i32); denials += 1; }
                    }
                }
            }
        }
    }
    tape.flush().unwrap();
    let result = format!("{cases} normal, {denials} physical denials, {settlements} explicit settlements");
    println!("{result}");
    fs::write(report, result).unwrap();
}
