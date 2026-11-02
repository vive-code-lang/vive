use std::env;

fn main() {
    let mut args = env::args().skip(1);
    let header = args.next().expect("header");
    let symbol = args.next().expect("export symbol");
    let output = args.next().expect("Rust output file");
    bindgen::Builder::default()
        .header(header)
        .allowlist_function(&symbol)
        .allowlist_type(format!("{symbol}_result"))
        .rust_target(bindgen::RustTarget::stable(95, 0).unwrap_or_else(|err| panic!("{err}")))
        .rust_edition(bindgen::RustEdition::Edition2024)
        .generate_comments(false)
        .formatter(bindgen::Formatter::None)
        .generate().expect("typed C header")
        .write_to_file(output).expect("generated bindings");
}
