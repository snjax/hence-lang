"""The stored builds of solc and Vyper are the files of their manifest, and the script reads their bytes rightly."""
import json
import unittest

import compiled_corpus as corpus
import core


class CompiledCorpusTest(unittest.TestCase):
    def test_the_files_are_those_of_the_manifest(self):
        self.assertFalse(corpus.check(compile_again=False))

    def test_opcodes_leave_out_data_behind_the_code(self):
        # PUSH1 0 DUP1 REVERT, then the bytes of ADDMOD, then JUMPDEST STOP and the bytes of MULMOD
        self.assertEqual(corpus.opcodes(bytes.fromhex("600080fd085b0009")), "005b6080fd")

    def test_a_checksum_behind_the_code_is_no_lock(self):
        # The metadata of these builds has a byte that would be TLOAD or TSTORE as an instruction. No contract here uses them.
        for place in corpus.FOLDER.glob("*/*/runtime.hex"):
            self.assertFalse({0x5C, 0x5D} & set(core.opcodes(bytes.fromhex(place.read_text()))), place.parent)

    def test_nothing_runs_in_the_metadata(self):
        # STOP, then the CBOR of solc 0.4 whose hash has a JUMPDEST and a TSTORE in it.
        data = "a1" + "65" + b"bzzr0".hex() + "5820" + "5b5d" * 16 + "0029"
        self.assertEqual(set(core.opcodes(bytes.fromhex("00" + data))), {0x00})
        self.assertIn(0x5D, set(core.opcodes(bytes.fromhex("00" + data[:-4] + "0000"))))

    def test_a_push_hides_its_bytes(self):
        self.assertEqual(corpus.opcodes(bytes.fromhex("61085b00")), "0061")

    def test_the_runtime_of_vyper_is_inside_its_creation_code(self):
        for place in corpus.FOLDER.glob("*/vyper-0.4.*"):
            creation = (place / "creation.hex").read_text().strip()
            self.assertEqual(corpus.installed(creation), (place / "runtime.hex").read_text().strip(), place)

    def test_every_build_names_its_methods(self):
        for place in corpus.FOLDER.glob("*/*/build.json"):
            facts = json.loads(place.read_text())
            code = (place.parent / "runtime.hex").read_text()
            self.assertTrue(facts["methods"], place)
            # A selector with leading zeros is pushed without them.
            for method, selector in facts["methods"].items():
                self.assertTrue(selector.lstrip("0") in code, f"{place.parent}: {method}")


if __name__ == "__main__":
    unittest.main()
