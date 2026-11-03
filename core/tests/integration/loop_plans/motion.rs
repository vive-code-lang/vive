mod direct { include!(concat!(env!("VIVE_TEST_EXPORTS"), "/direct.rs")); }
include!(concat!(env!("VIVE_TEST_EXPORTS"), "/vive_motion.rs"));

fn main() {
    let rows = std::fs::read_to_string(std::env::args().nth(1).unwrap()).unwrap();
    for row in rows.lines() {
        let (data, words) = row.split_once(' ').unwrap();
        let bytes: Vec<u8> = if data == "-" { vec![] } else {
            data.split(',').map(|v| v.parse().unwrap()).collect()
        };
        let args: Vec<u64> = words.split_whitespace().map(|v| v.parse().unwrap()).collect();
        let expected = (args[4], args[5], args[6]);
        let native = vive_motion::call(&bytes, args[0], args[1], args[2], args[3]);
        assert!(native.ok, "{row}");
        assert_eq!((native.out_status, native.out_last, native.out_value), expected, "{row}");
        assert_eq!(direct::evaluate(&bytes, args[0], args[1], args[2], args[3]), Some(expected), "{row}");
    }
    println!("{} motion histories matched reference, C and Rust", rows.lines().count());
}
