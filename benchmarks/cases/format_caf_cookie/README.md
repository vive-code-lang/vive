# CAF ALAC cookie

This case takes the exact 24-byte modern ALAC cookie from the historical `alac-modern` profile and checks every byte of its 36-byte codec box. Setup also verifies the older `frmaalac` wrapper used by the registered fixture. The original process opens real files and handles codec metadata for six profiles. [Retained ALAC reader](../format_shared/archive/caf_cookie.vive)
