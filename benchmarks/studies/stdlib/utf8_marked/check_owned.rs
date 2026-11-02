// Compare the complete destination outside the historical instruction receiver.
#[allow(dead_code)]
mod historical {
    include!(env!("VIVE_UTF8_OWNER_DRIVER"));

    pub fn check(n: usize, shape: &str, action: u64) {
        let motif: &[u8] = match shape {
            "ascii" => b"A",
            "two" => "ñ".as_bytes(),
            "mixed" => "A¢B🙂星éCDE".as_bytes(),
            _ => unreachable!(),
        };
        let raw: Vec<_> = motif.iter().copied().cycle().take(n).collect();
        let mut expected = vec![0xa5; n];
        let mut actual = expected.clone();
        let cut = n / 2;
        let expected_code = stock(&raw, &mut expected, action, cut);
        let mut code = 0;
        assert!(unsafe { vive_text(raw.as_ptr(), n, actual.as_mut_ptr(), n,
                                   action, cut as u64, &mut code) });
        assert_eq!(code, expected_code);
        assert_eq!(actual, expected);
    }
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    historical::check(args[1].parse().unwrap(), &args[2], args[3].parse().unwrap());
}
