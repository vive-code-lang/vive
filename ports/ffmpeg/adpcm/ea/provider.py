"""Electronic Arts predictive ADPCM registered decoder exports."""

ROOTS = {"ea/ea.vive": ("ea_packet", "ea_packed", "ea_r_plane", "ea_xas_plane")}
DECODERS = {name: "vive_ea_frame" for name in (
    "ADPCM_EA", "ADPCM_EA_MAXIS_XA", "ADPCM_EA_R1", "ADPCM_EA_R2",
    "ADPCM_EA_R3", "ADPCM_EA_XAS",
)}
