# Research showcase

A static page that explains quotient linear-programming bounds and indexes the studies in this repository. It is plain HTML, CSS and JavaScript with no build step and no external scripts, styles or fonts.

Intended address: <https://foundation-0.github.io/quotient-lp-bounds/>

## Turn on GitHub Pages

Pages is off for this repository and nothing here turns it on. After this folder is on `main`, a repository admin can enable it:

1. Open **Settings**, then **Pages**.
2. Under **Build and deployment**, set **Source** to **Deploy from a branch**.
3. Set **Branch** to `main` and the folder to `/docs`, then choose **Save**.
4. When the deployment finishes, open the address above.

No workflow, token, secret or custom domain is needed. `.nojekyll` makes Pages serve the files as they are.

All page assets use relative links, so the page works under `/quotient-lp-bounds/`. Only the canonical link and the social card tags use the full address, because those must be absolute. If the address changes, replace it in the `<head>` of `index.html`.

## Preview locally

```sh
python3 -m http.server 8000 --directory docs
```

Then open <http://localhost:8000/>. Opening `index.html` straight from disk also works, except for the certificate check, which has to load a file.

## Files

| Path | Contents |
|---|---|
| `index.html` | The page, including every table the charts read |
| `assets/site.css`, `assets/site.js` | Styles and behaviour |
| `assets/data/certificate.json` | Unchanged copy of the root `certificate.json`, used by the in-browser check |
| `assets/card.png` | 1200 × 630 card for Open Graph and X |
| `assets/fonts/` | STIX Two Text and Hanken Grotesk, subset, with their licences |

## Keep it accurate

- Source links are pinned to the commit the page describes. When results change, update the text, the commit and the links together.
- If the root `certificate.json` changes, copy it to `assets/data/` again.
- `tests/test_docs_site.py` checks that local links resolve, that nothing loads from another site, that the certificate copy is identical, and that the card has the right size. It runs with the other tests.
- Keep the three labels apart: known values, bounds with a gap, and candidate improvements. A candidate is relative to the sources a study located on its stated date.
