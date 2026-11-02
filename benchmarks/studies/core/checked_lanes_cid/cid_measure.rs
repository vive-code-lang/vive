use defra_core::block::generate_cid_from_bytes;
use std::{env, fs, hint::black_box};

unsafe extern "C" {
    fn measure_start();
    fn measure_stop();
}

fn main() {
    let input = fs::read(env::args().nth(1).unwrap()).unwrap();
    let expected = "bafyreif4yfkwyuo56dpvnp22y2sx73yrkih2pczacbkbqm6hkchkzaklxq";
    println!("x86 SHA instruction feature {}", std::is_x86_feature_detected!("sha"));
    let mut cid = generate_cid_from_bytes(&input).unwrap();
    assert_eq!(cid.to_string(), expected);
    unsafe { measure_start() }
    for _ in 0..128 {
        cid = black_box(generate_cid_from_bytes(black_box(&input)).unwrap());
    }
    unsafe { measure_stop() }
    assert_eq!(cid.to_string(), expected);
    println!("128 original {}-byte parent block CIDs matched {}", input.len(), cid);
}
