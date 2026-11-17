vps_writer_probe := $(dir $(lastword $(MAKEFILE_LIST)))check_writer.c

# The QSV object can be checked without configuring an Intel device. Give
# this explicit build the same private headers as an enabled libavcodec unit.
libavcodec/hevc/ps_enc.o: CPPFLAGS += -DHAVE_AV_CONFIG_H -DBUILDING_avcodec

# The pinned QSV helper uses its opaque encoder context only in the signature.
# Compile its unchanged body with the real RBSP, SPS and byte-stream services.
qsv-vps-helper.inc: $(SRC_PATH)/libavcodec/qsvenc_hevc.c
	sed -n '/^static int generate_fake_vps(/,/^}/p' "$<" > "$@"

hevc-vps-writer-client: $(vps_writer_probe) qsv-vps-helper.inc libavcodec/hevc/ps_enc.o $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -DBUILDING_avcodec -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavcodec" -c "$(vps_writer_probe)" -o "$@.o"
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) "$@.o" libavcodec/hevc/ps_enc.o $(FF_EXTRALIBS))
