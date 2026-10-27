fn main() {
    let root = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    let package = std::env::var("CARGO_PKG_NAME").unwrap();
    println!("cargo:rustc-link-search=native={root}/vive-native");
    println!("cargo:rustc-link-lib=static=vive_{package}");
    println!("cargo:rerun-if-changed={root}/vive-native/libvive_{package}.a");
}
