format_nal_probe := $(dir $(lastword $(MAKEFILE_LIST)))probe.c
format_nal_names := -Dff_nal_find_startcode=stock_start -Dff_nal_mp4_find_startcode=stock_mp4 \
                    -Dff_nal_unit_extract_rbsp=stock_rbsp -Dff_nal_parse_units=stock_parse \
                    -Dff_nal_units_create_list=stock_create -Dff_nal_units_write_list=stock_write \
                    -Dff_nal_parse_units_buf=stock_parse_buf

format-nal-client: $(format_nal_probe) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" $(format_nal_names) -c "$(NAL_STOCK_SRC)/libavformat/nal.c" -o stock-format-nal.o
	$(CC) $(CPPFLAGS) $(CFLAGS) -I. -I"$(SRC_PATH)" -c "$(format_nal_probe)" -o format-nal-client.o
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) format-nal-client.o stock-format-nal.o $(FF_EXTRALIBS))
