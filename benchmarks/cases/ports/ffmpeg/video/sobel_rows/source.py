from benchmarks.studies.ffmpeg.sobel_frames.fixture import WIDTH, hd_inputs


def write_source(root, work):
    original = root / "benchmarks/studies/ffmpeg/sobel_frames/rows.vive"
    source = work / "rows.vive"
    # The historical Sobel graph patches use the original worker headers.
    text = original.read_text().replace("import storage\n", "")
    source.write_text(text.replace("\nproc ", "\npub proc ").replace("\nprivate proc ", "\nproc "))
    return source


def write_fixtures(root, work, prepared):
    source, expected = hd_inputs(work / "frame")
    gray, stock = source.read_bytes(), expected.read_bytes()
    rows = (1, 254, 511, 917)
    (prepared / "rows.input").write_bytes(b"".join(gray[(y-1)*WIDTH:(y+2)*WIDTH] for y in rows))
    (prepared / "rows.stock").write_bytes(b"".join(stock[y*WIDTH+1:(y+1)*WIDTH-1] for y in rows))
