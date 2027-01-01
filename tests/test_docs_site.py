"""Static checks for the showcase page in docs/. Standard library only."""
import re
import struct
import unittest
from html.parser import HTMLParser
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parent.parent
DOCS = ROOT / "docs"
LOADING = {("script", "src"), ("img", "src"), ("source", "src"), ("iframe", "src"), ("link", "href")}


class Page(HTMLParser):
    def __init__(self):
        super().__init__()
        self.ids, self.links, self.loads, self.meta = [], [], [], {}

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if "id" in a:
            self.ids.append(a["id"])
        if tag == "meta":
            self.meta[a.get("property") or a.get("name")] = a.get("content")
        if tag == "a" and "href" in a:
            self.links.append(a["href"])
        for name in ("src", "href"):
            if (tag, name) in LOADING and name in a and a.get("rel") != "canonical":
                self.loads.append(a[name])


class DocsSiteTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.page = Page()
        cls.page.feed((DOCS / "index.html").read_text(encoding="utf-8"))

    def test_ids_are_unique_and_fragments_resolve(self):
        ids = self.page.ids
        self.assertEqual(len(ids), len(set(ids)))
        for link in self.page.links:
            if link.startswith("#"):
                self.assertIn(link[1:], ids)

    def test_nothing_loads_from_another_site(self):
        self.assertTrue(self.page.loads)
        for url in self.page.loads:
            self.assertFalse(urlsplit(url).scheme or url.startswith("/"), url)
        css = (DOCS / "assets/site.css").read_text(encoding="utf-8")
        for url in re.findall(r"url\(\"?([^\")]+)", css):
            self.assertFalse(urlsplit(url).scheme or url.startswith("/"), url)
            self.assertTrue((DOCS / "assets" / url).is_file(), url)
        self.assertNotIn("@import", css)
        script = (DOCS / "assets/site.js").read_text(encoding="utf-8")
        self.assertEqual(re.findall(r"fetch\(\"([^\"]+)", script), ["assets/data/certificate.json"])

    def test_local_files_exist(self):
        for url in self.page.loads + self.page.links:
            parts = urlsplit(url)
            if not parts.scheme and parts.path:
                self.assertTrue((DOCS / unquote(parts.path)).is_file(), url)

    def test_certificate_copy_is_identical(self):
        self.assertEqual((DOCS / "assets/data/certificate.json").read_bytes(), (ROOT / "certificate.json").read_bytes())

    def test_social_card(self):
        data = (DOCS / "assets/card.png").read_bytes()
        self.assertEqual(data[:8], b"\x89PNG\r\n\x1a\n")
        self.assertEqual(struct.unpack(">II", data[16:24]), (1200, 630))
        meta = self.page.meta
        self.assertEqual((meta["og:image:width"], meta["og:image:height"]), ("1200", "630"))
        self.assertEqual(meta["twitter:card"], "summary_large_image")
        for key in ("og:image", "twitter:image"):
            self.assertEqual(meta[key], meta["og:url"] + "assets/card.png")


if __name__ == "__main__":
    unittest.main()
