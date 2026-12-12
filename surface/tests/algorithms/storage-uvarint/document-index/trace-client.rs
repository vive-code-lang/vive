// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
mod port {
    include!(env!("VIVE_KEY_BINDING"));
}

fn main() {
    for request in std::env::args().skip(1) {
        let (id, mode) = request.split_once(':').expect("ID:primary or ID:alias");
        let alias = match mode {
            "primary" => false,
            "alias" => true,
            _ => panic!("unknown key mode"),
        };
        let bytes = port::key(id.parse().expect("unsigned ID"), alias);
        print!("VIVE_KEY_BYTES ");
        for byte in bytes {
            print!("{byte:02x}");
        }
        println!();
    }
}
