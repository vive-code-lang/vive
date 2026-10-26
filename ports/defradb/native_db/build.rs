fn main() {
    let db = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    println!("cargo:rustc-link-search=native={db}/vive-native");
    println!("cargo:rustc-link-lib=static=vive_db");
    println!("cargo:rerun-if-changed={db}/vive-native/libvive_db.a");
}
