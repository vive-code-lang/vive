# Blu-ray URLs

Surface checks reported disc capabilities, selects the longest eligible
playlist when none is given, configures angle and chapter, and implements
seeking and EOF. The adapter calls libbluray for disc access and navigation.

Use `disc.py OUT --ffmpeg FFMPEG --tsmuxer TSMUXER` to author two unencrypted
BDMV titles with distinct lengths and chapter marks. Run
`check.py BUILD --disc OUT/disc` against registered stock and checked FFmpeg
builds. The test compares complete FFmpeg copies of both titles with reads
through libbluray itself, and compares relative and end-relative seeks with the
native disc cursor. The upstream URL passes both offsets to an absolute seek.
