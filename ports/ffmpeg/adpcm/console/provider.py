"""Checked PlayStation and Nintendo console ADPCM decoders."""
ROOTS = {"console/console.vive": ("console_packet", "console_plane")}
DECODERS = {f"ADPCM_{name.upper()}": f"vive_{name}_frame"
            for name in ("psx", "psxc", "xa", "xmd", "afc", "dtk", "thp", "thp_le", "n64", "mtaf")}
